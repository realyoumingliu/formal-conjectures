import WOWII190.TreeExt

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Reusable `parentSubgraph` & `isTree_parentSubgraph` (0 sorry) -/

def parentSubgraph (G : SimpleGraph V) (m : ℕ) (v : Fin (m + 1) → V)
    (par : ∀ i : Fin (m + 1), 0 < i.1 → Fin (m + 1))
    (hpar_adj : ∀ i (hi : 0 < i.1), G.Adj (v i) (v (par i hi))) : Subgraph G where
  verts := Set.range v
  Adj := fun a b =>
    (∃ (i : Fin (m + 1)) (hi : 0 < i.1), a = v i ∧ b = v (par i hi)) ∨
    (∃ (i : Fin (m + 1)) (hi : 0 < i.1), b = v i ∧ a = v (par i hi))
  adj_sub := by
    intro a b h
    rcases h with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · exact hpar_adj i hi
    · exact (hpar_adj i hi).symm
  edge_vert := by
    intro a b h
    rcases h with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · exact ⟨i, rfl⟩
    · exact ⟨par i hi, rfl⟩
  symm := ⟨fun a b h => by
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩

omit [Fintype V] [DecidableEq V] in
lemma isTree_addLeafSub (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Subgraph G) (hTree : IsTree T.coe)
    (x y : V) (hx : x ∉ T.verts) (hy : y ∈ T.verts) (hadj : G.Adj x y) :
    IsTree (addLeafSub T x y hy hadj).coe := by
  let T' := addLeafSub T x y hy hadj
  have hx_adj : ∀ z : V, T'.Adj x z ↔ z = y := by
    intro z
    constructor
    · intro h
      rcases h with hT | ⟨_, rfl⟩ | ⟨hxy, _⟩
      · exact absurd (T.edge_vert hT) hx
      · rfl
      · exact absurd (hxy ▸ hy) hx
    · rintro rfl; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hT'_conn : T'.coe.Connected := by
    haveI : Nonempty T'.verts := ⟨⟨x, Set.mem_insert x T.verts⟩⟩
    have hT_reach : ∀ (a b : T.verts),
        T'.coe.Reachable ⟨a.1, Set.mem_insert_of_mem x a.2⟩ ⟨b.1, Set.mem_insert_of_mem x b.2⟩ := by
      intro a b
      obtain ⟨p⟩ := hTree.connected a b
      let f : T.coe →g T'.coe := ⟨fun v => ⟨v.1, Set.mem_insert_of_mem x v.2⟩, fun h => Or.inl h⟩
      exact ⟨p.map f⟩
    have h_to_y : ∀ a : T'.verts, T'.coe.Reachable a ⟨y, Set.mem_insert_of_mem x hy⟩ := by
      rintro ⟨a, ha⟩
      rcases ha with rfl | haT
      · exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact hT_reach ⟨a, haT⟩ ⟨y, hy⟩
    exact SimpleGraph.Connected.mk fun a b => (h_to_y a).trans (h_to_y b).symm
  have hT'_acyc : T'.coe.IsAcyclic := by
    intro ⟨v, hv⟩ p hp
    have hno_x : ∀ w ∈ p.support, w.1 ∈ T.verts := by
      intro ⟨w, hw⟩ hwmem
      rcases hw with rfl | hwT
      · exfalso
        have huniq : ∀ a b : T'.verts, T'.coe.Adj ⟨w, Set.mem_insert w T.verts⟩ a →
            T'.coe.Adj ⟨w, Set.mem_insert w T.verts⟩ b → a = b := by
          intro ⟨a, _⟩ ⟨b, _⟩ ha hb
          exact Subtype.ext (((hx_adj a).mp ha).trans ((hx_adj b).mp hb).symm)
        exact not_mem_support_of_isCycle_of_unique_adj p hp ⟨w, Set.mem_insert w T.verts⟩ huniq hwmem
      · exact hwT
    have hstep : ∀ {a b : T'.verts}, (ha : a.1 ∈ T.verts) → (hb : b.1 ∈ T.verts) →
        T'.coe.Adj a b → T.coe.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b ha hb h
      rcases h with hT | ⟨hax, _⟩ | ⟨_, hbx⟩
      · exact hT
      · exact absurd (hax ▸ ha) hx
      · exact absurd (hbx ▸ hb) hx
    let pT := liftWalkSub hstep p hno_x
    have hpT : pT.IsCycle := by
      have hne : pT ≠ .nil := by
        intro hnil
        have : pT.length = 0 := by rw [hnil]; rfl
        rw [length_liftWalkSub] at this
        have := hp.three_le_length; omega
      have hedges : pT.edges.Nodup := by
        have hnod := hp.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        rw [← edges_liftWalkSub hstep p hno_x] at hnod
        exact List.Nodup.of_map _ hnod
      have htail : pT.support.tail.Nodup := by
        have h1 : pT.support.tail.map Subtype.val = p.support.tail.map Subtype.val := by
          rw [List.map_tail, List.map_tail, support_liftWalkSub]
        have hnod := hp.support_nodup.map Subtype.val_injective
        rw [← h1] at hnod
        exact List.Nodup.of_map _ hnod
      exact ⟨⟨⟨hedges⟩, hne⟩, htail⟩
    exact hTree.isAcyclic pT hpT
  exact ⟨hT'_conn, hT'_acyc⟩

omit [Fintype V] [DecidableEq V] in
lemma isTree_parentSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (v : Fin (m + 1) → V) (hv : Function.Injective v)
      (par : ∀ i : Fin (m + 1), 0 < i.1 → Fin (m + 1))
      (hpar_lt : ∀ i (hi : 0 < i.1), (par i hi).1 < i.1)
      (hpar_adj : ∀ i (hi : 0 < i.1), G.Adj (v i) (v (par i hi))),
      IsTree (parentSubgraph G m v par hpar_adj).coe
  | 0, v, hv, par, _, hpar_adj => by
    let T := parentSubgraph G 0 v par hpar_adj
    have huniq : ∀ x : T.verts, x = ⟨v 0, ⟨0, rfl⟩⟩ := by
      rintro ⟨x, ⟨i, rfl⟩⟩
      exact Subtype.ext (congrArg v (Fin.eq_zero i))
    haveI : Nonempty T.verts := ⟨⟨v 0, ⟨0, rfl⟩⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun x y => ?_, ?_⟩
    · rw [huniq x, huniq y]
    · intro x p hp
      have hlen := hp.three_le_length
      cases p with
      | nil => simp at hlen
      | @cons _ y _ hadj _ =>
        exact absurd ((huniq x).trans (huniq y).symm) hadj.ne
  | m + 1, v, hv, par, hpar_lt, hpar_adj => by
    let v' : Fin (m + 1) → V := fun i => v i.castSucc
    have hv' : Function.Injective v' := fun i j h => Fin.castSucc_injective _ (hv h)
    let par' : ∀ i : Fin (m + 1), 0 < i.1 → Fin (m + 1) := fun i hi =>
      ⟨(par i.castSucc hi).1, by have := hpar_lt i.castSucc hi; omega⟩
    have hpar'_lt : ∀ i (hi : 0 < i.1), (par' i hi).1 < i.1 := fun i hi => hpar_lt i.castSucc hi
    have hpar'_adj : ∀ i (hi : 0 < i.1), G.Adj (v' i) (v' (par' i hi)) := fun i hi => by
      have heq : v' (par' i hi) = v (par i.castSucc hi) := by simp [v', par', Fin.castSucc]
      rw [heq]; exact hpar_adj i.castSucc hi
    have hTree' : IsTree (parentSubgraph G m v' par' hpar'_adj).coe :=
      isTree_parentSubgraph G m v' hv' par' hpar'_lt hpar'_adj
    let last : Fin (m + 2) := Fin.last (m + 1)
    have hlast_pos : 0 < last.1 := by simp [last]
    let p_last : Fin (m + 1) := ⟨(par last hlast_pos).1, by have := hpar_lt last hlast_pos; omega⟩
    have hx_not : v last ∉ (parentSubgraph G m v' par' hpar'_adj).verts := by
      rintro ⟨i, hi⟩
      have : i.1 = m + 1 := congrArg Fin.val (hv hi)
      omega
    have hy_in : v' p_last ∈ (parentSubgraph G m v' par' hpar'_adj).verts := ⟨p_last, rfl⟩
    have hplast_eq : v' p_last = v (par last hlast_pos) := by simp [v', p_last, Fin.castSucc]
    have hadj_last : G.Adj (v last) (v' p_last) := by
      rw [hplast_eq]; exact hpar_adj last hlast_pos
    let T_add := addLeafSub (parentSubgraph G m v' par' hpar'_adj) (v last) (v' p_last) hy_in hadj_last
    have hEqSub : parentSubgraph G (m + 1) v par hpar_adj = T_add := by
      ext x y
      · simp only [parentSubgraph, T_add, addLeafSub, Set.mem_range, Set.mem_insert_iff]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases hil : i.1 = m + 1
          · left; exact congrArg v (Fin.ext hil)
          · right; exact ⟨⟨i.1, by omega⟩, by simp [v', Fin.castSucc]⟩
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨last, rfl⟩
          · exact ⟨j.castSucc, rfl⟩
      · simp only [parentSubgraph, T_add, addLeafSub]
        constructor
        · intro h
          rcases h with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
          · by_cases hil : i.1 = m + 1
            · have heq : i = last := Fin.ext hil
              subst heq
              exact Or.inr (Or.inl ⟨rfl, hplast_eq.symm⟩)
            · left; left
              refine ⟨⟨i.1, by omega⟩, hi, by simp [v', Fin.castSucc], ?_⟩
              simp [v', par', Fin.castSucc]
          · by_cases hil : i.1 = m + 1
            · have heq : i = last := Fin.ext hil
              subst heq
              exact Or.inr (Or.inr ⟨hplast_eq.symm, rfl⟩)
            · left; right
              refine ⟨⟨i.1, by omega⟩, hi, by simp [v', Fin.castSucc], ?_⟩
              simp [v', par', Fin.castSucc]
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rcases h with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
            · left; refine ⟨j.castSucc, hj, rfl, ?_⟩; simp [v', par', Fin.castSucc]
            · right; refine ⟨j.castSucc, hj, rfl, ?_⟩; simp [v', par', Fin.castSucc]
          · left; exact ⟨last, hlast_pos, rfl, hplast_eq⟩
          · right; exact ⟨last, hlast_pos, rfl, hplast_eq⟩
    rw [hEqSub]
    exact isTree_addLeafSub G _ hTree' (v last) (v' p_last) hx_not hy_in hadj_last

omit [Fintype V] [DecidableEq V] in
lemma degree_eq_one_of_unique_neighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : Subgraph G) (u w : V) (huniq : ∀ z : V, T.Adj u z ↔ z = w)
    (inst : Fintype (T.neighborSet u)) : @Subgraph.degree V G T u inst = 1 := by
  have hns : T.neighborSet u = {w} := by
    ext z; simp only [Subgraph.mem_neighborSet, Set.mem_singleton_iff]; exact huniq z
  change @Fintype.card (T.neighborSet u) inst = 1
  rw [@Fintype.card_congr _ _ inst _ (Equiv.setCongr hns)]
  exact Fintype.card_unique

/-! ## Indexed Path Representation (`PathVec`) & Conversion to `Walk` -/

structure PathVec (G : SimpleGraph V) (k : ℕ) where
  f : Fin (k + 1) → V
  inj : Function.Injective f
  adj : ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)

def PathVec.toWalkAux {G : SimpleGraph V} :
    ∀ (k : ℕ) (f : Fin (k + 1) → V),
      (∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) →
      G.Walk (f 0) (f (Fin.last k))
  | 0, _, _ => .nil
  | k + 1, f, hadj =>
    .cons (hadj 0) (PathVec.toWalkAux k (fun i => f i.succ) (fun i => hadj i.succ))

omit [Fintype V] [DecidableEq V] in
lemma PathVec.support_toWalkAux {G : SimpleGraph V} :
    ∀ (k : ℕ) (f : Fin (k + 1) → V)
      (hadj : ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)),
      (PathVec.toWalkAux k f hadj).support = List.ofFn f
  | 0, f, _ => by simp [PathVec.toWalkAux, List.ofFn_succ]
  | k + 1, f, hadj => by
    rw [PathVec.toWalkAux, SimpleGraph.Walk.support_cons, List.ofFn_succ]
    congr 1
    exact PathVec.support_toWalkAux k (fun i => f i.succ) (fun i => hadj i.succ)

lemma PathVec.isHamiltonian_of_card_eq {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hcard : k + 1 = Fintype.card V) :
    (PathVec.toWalkAux k P.f P.adj).IsHamiltonian := by
  have hbij : Function.Bijective P.f :=
    (Fintype.bijective_iff_injective_and_card P.f).mpr ⟨P.inj, by simpa using hcard⟩
  intro v
  rw [PathVec.support_toWalkAux]
  have hnod : (List.ofFn P.f).Nodup := List.nodup_ofFn.mpr P.inj
  have hmem : v ∈ List.ofFn P.f := by
    obtain ⟨i, rfl⟩ := hbij.2 v
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have hle : (List.ofFn P.f).count v ≤ 1 := List.nodup_iff_count_le_one.mp hnod v
  have hpos : 0 < (List.ofFn P.f).count v := List.count_pos_iff.mpr hmem
  omega

def PathVec.reverse {G : SimpleGraph V} {k : ℕ} (P : PathVec G k) : PathVec G k where
  f := fun i => P.f i.rev
  inj := fun i j h => Fin.rev_injective (P.inj h)
  adj := fun i => by
    have h := (P.adj ⟨k - 1 - i.1, by omega⟩).symm
    convert h using 2 <;> (apply Fin.ext; simp [Fin.rev]; try omega)

omit [Fintype V] [DecidableEq V] in
lemma PathVec.reverse_zero {G : SimpleGraph V} {k : ℕ} (P : PathVec G k) :
    P.reverse.f 0 = P.f (Fin.last k) := by
  simp [PathVec.reverse]

omit [Fintype V] [DecidableEq V] in
lemma PathVec.reverse_last {G : SimpleGraph V} {k : ℕ} (P : PathVec G k) :
    P.reverse.f (Fin.last k) = P.f 0 := by
  simp [PathVec.reverse]

omit [DecidableEq V] in
lemma exists_max_pathVec [Nonempty V] (G : SimpleGraph V) :
    ∃ k : ℕ, ∃ _ : PathVec G k, ∀ k' : ℕ, PathVec G k' → k' ≤ k := by
  have hbound : ∀ k : ℕ, PathVec G k → k < Fintype.card V := fun k P => by
    have hle := Fintype.card_le_of_injective P.f P.inj
    simp only [Fintype.card_fin] at hle; omega
  let S : Finset ℕ := (Finset.range (Fintype.card V)).filter (fun k => Nonempty (PathVec G k))
  have hne : S.Nonempty := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr Fintype.card_pos,
      ⟨⟨fun _ => v0, fun i j _ => Fin.eq_zero i |>.trans (Fin.eq_zero j).symm,
        fun i => Fin.elim0 i⟩⟩⟩⟩
  let k := S.max' hne
  have hk : k ∈ S := Finset.max'_mem S hne
  obtain ⟨P⟩ := (Finset.mem_filter.mp hk).2
  refine ⟨k, P, fun k' P' => ?_⟩
  exact Finset.le_max' S k' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbound k' P'), ⟨P'⟩⟩)

/-! ## Longest-Path Forbidden Configurations for `s = 2` -/

omit [Fintype V] [DecidableEq V] in
lemma max_path_not_adj_outside_start {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) {w : V} (hw : w ∉ Set.range P.f) :
    ¬ G.Adj (P.f 0) w := by
  intro hadj
  let g : Fin (k + 2) → V := fun i =>
    if h : i.1 = 0 then w else P.f ⟨i.1 - 1, by omega⟩
  have hginj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (hi.trans hj.symm)
    · exact absurd ⟨_, hij.symm⟩ hw
    · exact absurd ⟨_, hij⟩ hw
    · have := congrArg Fin.val (P.inj hij); dsimp at this; exact Fin.ext (by omega)
  have hgadj : ∀ i : Fin (k + 1), G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases hi : i.1 = 0
    · have h1 : ¬ (i.1 + 1 = 0) := by omega
      rw [dif_pos hi, dif_neg h1]
      convert hadj.symm using 2; apply Fin.ext; dsimp; change i.1 + 1 - 1 = 0; omega
    · have h1 : ¬ (i.1 + 1 = 0) := by omega
      rw [dif_neg hi, dif_neg h1]
      have := P.adj ⟨i.1 - 1, by omega⟩
      convert this using 2 <;> (apply Fin.ext; simp; try omega)
  have := hmax (k + 1) ⟨g, hginj, hgadj⟩
  omega

omit [Fintype V] [DecidableEq V] in
lemma max_path_not_adj_ends {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) {w : V} (hw : w ∉ Set.range P.f)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) (hmadj : G.Adj (P.f ⟨m, by omega⟩) w) :
    ¬ G.Adj (P.f 0) (P.f (Fin.last k)) := by
  intro hend
  let g : Fin (k + 2) → V := fun i =>
    if h0 : i.1 = 0 then w
    else if h1 : i.1 ≤ k + 1 - m then P.f ⟨m + i.1 - 1, by omega⟩
    else P.f ⟨i.1 - (k + 2 - m), by omega⟩
  have hginj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    split_ifs at hij with hi0 hi1 hj0 hj1 hj0 hj1 hj0 hj1
    · exact Fin.ext (by omega)
    · exact absurd ⟨_, hij.symm⟩ hw
    · exact absurd ⟨_, hij.symm⟩ hw
    · exact absurd ⟨_, hij⟩ hw
    · have := congrArg Fin.val (P.inj hij); dsimp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val (P.inj hij); dsimp at this; omega
    · exact absurd ⟨_, hij⟩ hw
    · have := congrArg Fin.val (P.inj hij); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hij); dsimp at this; exact Fin.ext (by omega)
  have hgadj : ∀ i : Fin (k + 1), G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases h0 : i.1 = 0
    · have h0s : ¬ (i.1 + 1 = 0) := by omega
      have h1s : i.1 + 1 ≤ k + 1 - m := by omega
      rw [dif_pos h0, dif_neg h0s, dif_pos h1s]
      convert hmadj.symm using 2; apply Fin.ext; dsimp; omega
    · by_cases h1 : i.1 < k + 1 - m
      · have h1a : i.1 ≤ k + 1 - m := by omega
        have h0s : ¬ (i.1 + 1 = 0) := by omega
        have h1s : i.1 + 1 ≤ k + 1 - m := by omega
        rw [dif_neg h0, dif_pos h1a, dif_neg h0s, dif_pos h1s]
        have := P.adj ⟨m + i.1 - 1, by omega⟩
        convert this using 2 <;> (apply Fin.ext; simp; try omega)
      · by_cases h1eq : i.1 = k + 1 - m
        · have h1a : i.1 ≤ k + 1 - m := by omega
          have h0s : ¬ (i.1 + 1 = 0) := by omega
          have h1s : ¬ (i.1 + 1 ≤ k + 1 - m) := by omega
          rw [dif_neg h0, dif_pos h1a, dif_neg h0s, dif_neg h1s]
          convert hend.symm using 2 <;> (apply Fin.ext; simp [Fin.last]; try omega)
        · have h1a : ¬ (i.1 ≤ k + 1 - m) := by omega
          have h0s : ¬ (i.1 + 1 = 0) := by omega
          have h1s : ¬ (i.1 + 1 ≤ k + 1 - m) := by omega
          rw [dif_neg h0, dif_neg h1a, dif_neg h0s, dif_neg h1s]
          have := P.adj ⟨i.1 - (k + 2 - m), by omega⟩
          convert this using 2 <;> (apply Fin.ext; simp; try omega)
  have := hmax (k + 1) ⟨g, hginj, hgadj⟩
  omega

omit [Fintype V] [DecidableEq V] in
lemma max_path_not_adj_two_of_adj_one {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) {w : V} (hw : w ∉ Set.range P.f)
    (hk2 : 2 ≤ k) (h1adj : G.Adj (P.f ⟨1, by omega⟩) w) :
    ¬ G.Adj w (P.f ⟨2, by omega⟩) := by
  intro h2adj
  let g : Fin (k + 2) → V := fun i =>
    if h0 : i.1 ≤ 1 then P.f ⟨i.1, by omega⟩
    else if h2 : i.1 = 2 then w
    else P.f ⟨i.1 - 1, by omega⟩
  have hginj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    split_ifs at hij with hi0 hi2 hj0 hj2 hj0 hj2 hj0 hj2
    · have := congrArg Fin.val (P.inj hij); dsimp at this; exact Fin.ext (by omega)
    · exact absurd ⟨_, hij⟩ hw
    · have := congrArg Fin.val (P.inj hij); dsimp at this; omega
    · exact absurd ⟨_, hij.symm⟩ hw
    · exact Fin.ext (by omega)
    · exact absurd ⟨_, hij.symm⟩ hw
    · have := congrArg Fin.val (P.inj hij); dsimp at this; omega
    · exact absurd ⟨_, hij⟩ hw
    · have := congrArg Fin.val (P.inj hij); dsimp at this; exact Fin.ext (by omega)
  have hgadj : ∀ i : Fin (k + 1), G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases h0 : i.1 = 0
    · have ha : i.1 ≤ 1 := by omega
      have hb : i.1 + 1 ≤ 1 := by omega
      rw [dif_pos ha, dif_pos hb]
      have := P.adj ⟨0, by omega⟩
      convert this using 2 <;> exact Fin.ext (by simp [h0])
    · by_cases h1 : i.1 = 1
      · have ha : i.1 ≤ 1 := by omega
        have hb : ¬ (i.1 + 1 ≤ 1) := by omega
        have hc : i.1 + 1 = 2 := by omega
        rw [dif_pos ha, dif_neg hb, dif_pos hc]
        convert h1adj using 2; apply Fin.ext; simp; try omega
      · by_cases h2 : i.1 = 2
        · have ha : ¬ (i.1 ≤ 1) := by omega
          have hb : ¬ (i.1 + 1 ≤ 1) := by omega
          have hc : ¬ (i.1 + 1 = 2) := by omega
          rw [dif_neg ha, dif_pos h2, dif_neg hb, dif_neg hc]
          convert h2adj using 2; apply Fin.ext; simp; try omega
        · have hle : ¬ (i.1 ≤ 1) := by omega
          have hne2 : ¬ (i.1 = 2) := by omega
          have hles : ¬ (i.1 + 1 ≤ 1) := by omega
          have hne2s : ¬ (i.1 + 1 = 2) := by omega
          rw [dif_neg hle, dif_neg hne2, dif_neg hles, dif_neg hne2s]
          have := P.adj ⟨i.1 - 1, by omega⟩
          convert this using 2 <;> (apply Fin.ext; simp; try omega)
  have := hmax (k + 1) ⟨g, hginj, hgadj⟩
  omega

omit [Fintype V] [DecidableEq V] in
lemma max_path_not_adj_zero_two {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) {w : V} (hw : w ∉ Set.range P.f)
    {j : ℕ} (hj3 : 3 ≤ j) (hjk : j ≤ k)
    (h1adj : G.Adj (P.f ⟨1, by omega⟩) w) (hjadj : G.Adj w (P.f ⟨j, by omega⟩)) :
    ¬ G.Adj (P.f 0) (P.f ⟨2, by omega⟩) := by
  intro h02
  let g : Fin (k + 2) → V := fun i =>
    if h1 : i.1 ≤ j - 3 then P.f ⟨j - 1 - i.1, by omega⟩
    else if h2 : i.1 = j - 2 then P.f 0
    else if h3 : i.1 = j - 1 then P.f ⟨1, by omega⟩
    else if h4 : i.1 = j then w
    else P.f ⟨i.1 - 1, by omega⟩
  have hginj : Function.Injective g := by
    have hg_eq_w : ∀ x : Fin (k + 2), x.1 = j → g x = w := fun x hx => by
      dsimp only [g]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hx]
    have hg_in_range : ∀ x : Fin (k + 2), x.1 ≠ j → g x ∈ Set.range P.f := fun x hx => by
      dsimp only [g]
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    intro a b hab
    by_cases ha4 : a.1 = j
    · by_cases hb4 : b.1 = j
      · exact Fin.ext (ha4.trans hb4.symm)
      · have hgb : g b ∈ Set.range P.f := hg_in_range b hb4
        rw [← hab, hg_eq_w a ha4] at hgb
        exact absurd hgb hw
    · by_cases hb4 : b.1 = j
      · have hga : g a ∈ Set.range P.f := hg_in_range a ha4
        rw [hab, hg_eq_w b hb4] at hga
        exact absurd hga hw
      · dsimp only [g] at hab
        split_ifs at hab
        all_goals first
          | omega
          | (have h := congrArg Fin.val (P.inj hab); dsimp at h;
             exact Fin.ext (by omega))
  have hgadj : ∀ i : Fin (k + 1), G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases ha : i.1 < j - 3
    · have h1 : i.1 ≤ j - 3 := by omega
      have h1s : i.1 + 1 ≤ j - 3 := by omega
      rw [dif_pos h1, dif_pos h1s]
      have := (P.adj ⟨j - 2 - i.1, by omega⟩).symm
      convert this using 2 <;> (apply Fin.ext; simp; try omega)
    · by_cases hb : i.1 = j - 3
      · have h1 : i.1 ≤ j - 3 := by omega
        have h1s : ¬ (i.1 + 1 ≤ j - 3) := by omega
        have h2s : i.1 + 1 = j - 2 := by omega
        rw [dif_pos h1, dif_neg h1s, dif_pos h2s]
        convert h02.symm using 2; apply Fin.ext; simp; omega
      · by_cases hc : i.1 = j - 2
        · have h1 : ¬ (i.1 ≤ j - 3) := by omega
          have h1s : ¬ (i.1 + 1 ≤ j - 3) := by omega
          have h2s : ¬ (i.1 + 1 = j - 2) := by omega
          have h3s : i.1 + 1 = j - 1 := by omega
          rw [dif_neg h1, dif_pos hc, dif_neg h1s, dif_neg h2s, dif_pos h3s]
          exact P.adj ⟨0, by omega⟩
        · by_cases hd : i.1 = j - 1
          · have h1 : ¬ (i.1 ≤ j - 3) := by omega
            have h2 : ¬ (i.1 = j - 2) := by omega
            have h1s : ¬ (i.1 + 1 ≤ j - 3) := by omega
            have h2s : ¬ (i.1 + 1 = j - 2) := by omega
            have h3s : ¬ (i.1 + 1 = j - 1) := by omega
            have h4s : i.1 + 1 = j := by omega
            rw [dif_neg h1, dif_neg h2, dif_pos hd, dif_neg h1s, dif_neg h2s, dif_neg h3s, dif_pos h4s]
            exact h1adj
          · by_cases he : i.1 = j
            · have h1 : ¬ (i.1 ≤ j - 3) := by omega
              have h2 : ¬ (i.1 = j - 2) := by omega
              have h3 : ¬ (i.1 = j - 1) := by omega
              have h1s : ¬ (i.1 + 1 ≤ j - 3) := by omega
              have h2s : ¬ (i.1 + 1 = j - 2) := by omega
              have h3s : ¬ (i.1 + 1 = j - 1) := by omega
              have h4s : ¬ (i.1 + 1 = j) := by omega
              rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos he,
                  dif_neg h1s, dif_neg h2s, dif_neg h3s, dif_neg h4s]
              convert hjadj using 2; apply Fin.ext; simp; omega
            · have h1 : ¬ (i.1 ≤ j - 3) := by omega
              have h2 : ¬ (i.1 = j - 2) := by omega
              have h3 : ¬ (i.1 = j - 1) := by omega
              have h4 : ¬ (i.1 = j) := by omega
              have h1s : ¬ (i.1 + 1 ≤ j - 3) := by omega
              have h2s : ¬ (i.1 + 1 = j - 2) := by omega
              have h3s : ¬ (i.1 + 1 = j - 1) := by omega
              have h4s : ¬ (i.1 + 1 = j) := by omega
              rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4,
                  dif_neg h1s, dif_neg h2s, dif_neg h3s, dif_neg h4s]
              have := P.adj ⟨i.1 - 1, by omega⟩
              convert this using 2 <;> (apply Fin.ext; simp; try omega)
  have := hmax (k + 1) ⟨g, hginj, hgadj⟩
  omega

/-! ## The Two 4-Leaf Trees (Case 1 & Case 3) via `parentSubgraph` -/

lemma four_le_Ls_case1 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {k : ℕ} (P : PathVec G k) {w : V} (hw : w ∉ Set.range P.f)
    {m i : ℕ} (hm2 : 2 ≤ m) (hmk : m < k) (hi2 : 2 ≤ i) (hik : i < k)
    (hmadj : G.Adj (P.f ⟨m, by omega⟩) w)
    (hiadj : G.Adj (P.f 0) (P.f ⟨i, by omega⟩)) :
    (4 : ℝ) ≤ Ls G := by
  have hk3 : 3 ≤ k := by omega
  let v : Fin (k + 2) → V := fun t =>
    if h1 : t.1 ≤ k - 1 then P.f ⟨t.1 + 1, by omega⟩
    else if h2 : t.1 = k then P.f 0
    else w
  have hvinj : Function.Injective v := by
    intro a b hab
    dsimp only [v] at hab
    split_ifs at hab
    · have := congrArg Fin.val (P.inj hab); simp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val (P.inj hab); simp at this
    · exact absurd ⟨_, hab⟩ hw
    · have := congrArg Fin.val (P.inj hab); simp at this
    · exact Fin.ext (by omega)
    · exact absurd ⟨_, hab⟩ hw
    · exact absurd ⟨_, hab.symm⟩ hw
    · exact absurd ⟨_, hab.symm⟩ hw
    · exact Fin.ext (by omega)
  let par : ∀ t : Fin (k + 2), 0 < t.1 → Fin (k + 2) := fun t _ =>
    if h1 : t.1 ≤ k - 1 then ⟨t.1 - 1, by omega⟩
    else if h2 : t.1 = k then ⟨i - 1, by omega⟩
    else ⟨m - 1, by omega⟩
  have hpar_lt : ∀ t (ht : 0 < t.1), (par t ht).1 < t.1 := by
    intro t ht; dsimp only [par]; split_ifs <;> dsimp <;> omega
  have hpar_adj : ∀ t (ht : 0 < t.1), G.Adj (v t) (v (par t ht)) := by
    intro t ht
    by_cases h1 : t.1 ≤ k - 1
    · have hp : par t ht = ⟨t.1 - 1, by omega⟩ := by dsimp only [par]; rw [dif_pos h1]
      rw [hp]
      have hv1 : v t = P.f ⟨t.1 + 1, by omega⟩ := by dsimp only [v]; rw [dif_pos h1]
      have hv2 : v ⟨t.1 - 1, by omega⟩ = P.f ⟨t.1, by omega⟩ := by
        dsimp only [v]
        have h1p : (⟨t.1 - 1, by omega⟩ : Fin (k + 2)).1 ≤ k - 1 := by dsimp; omega
        rw [dif_pos h1p]
        congr 1; exact Fin.ext (by change (t.1 - 1) + 1 = t.1; omega)
      rw [hv1, hv2]
      exact (P.adj ⟨t.1, by omega⟩).symm
    · by_cases h2 : t.1 = k
      · have hp : par t ht = ⟨i - 1, by omega⟩ := by dsimp only [par]; rw [dif_neg h1, dif_pos h2]
        rw [hp]; dsimp only [v]
        have hip : i - 1 ≤ k - 1 := by omega
        rw [dif_neg h1, dif_pos h2, dif_pos hip]
        convert hiadj using 2; apply Fin.ext; simp; omega
      · have hp : par t ht = ⟨m - 1, by omega⟩ := by
          dsimp only [par]; rw [dif_neg h1, dif_neg h2]
        rw [hp]; dsimp only [v]
        have hmp : m - 1 ≤ k - 1 := by omega
        rw [dif_neg h1, dif_neg h2, dif_pos hmp]
        convert hmadj.symm using 2; apply Fin.ext; simp; omega
  let T := parentSubgraph G (k + 1) v par hpar_adj
  have hTree : IsTree T.coe := isTree_parentSubgraph G (k + 1) v hvinj par hpar_lt hpar_adj
  let t0 : Fin (k + 2) := ⟨0, by omega⟩
  let t1 : Fin (k + 2) := ⟨k - 1, by omega⟩
  let t2 : Fin (k + 2) := ⟨k, by omega⟩
  let t3 : Fin (k + 2) := ⟨k + 1, by omega⟩
  have hpar_val : ∀ (t : Fin (k + 2)) (ht : 0 < t.1), (par t ht).1 = 0 ↔ t.1 = 1 := by
    intro t ht; dsimp only [par]; split_ifs <;> dsimp <;> omega
  have hpar_not_leaf : ∀ (t : Fin (k + 2)) (ht : 0 < t.1),
      (par t ht).1 ≠ k - 1 ∧ (par t ht).1 ≠ k ∧ (par t ht).1 ≠ k + 1 := by
    intro t ht; dsimp only [par]; split_ifs <;> dsimp <;> omega
  have hdeg0 : ∀ (inst : Fintype (T.neighborSet (v t0))), @Subgraph.degree V G T (v t0) inst = 1 := by
    apply degree_eq_one_of_unique_neighbor T (v t0) (v ⟨1, by omega⟩)
    intro z
    constructor
    · rintro (⟨t, ht, hvt, rfl⟩ | ⟨t, ht, rfl, hvp⟩)
      · have := congrArg Fin.val (hvinj hvt); simp [t0] at this; omega
      · have h0 : (par t ht).1 = 0 := by simpa [t0] using congrArg Fin.val (hvinj hvp.symm)
        have ht1 : t.1 = 1 := (hpar_val t ht).mp h0
        exact congrArg v (Fin.ext ht1)
    · rintro rfl
      right
      refine ⟨⟨1, by omega⟩, by simp, rfl, congrArg v (Fin.ext ?_)⟩
      have h1le : (1 : ℕ) ≤ k - 1 := by omega
      change (0 : ℕ) = (par ⟨1, by omega⟩ (by simp)).1
      dsimp only [par]
      rw [dif_pos h1le]
  have hdeg_no_child : ∀ (u : Fin (k + 2)) (hu : 0 < u.1),
      (∀ (t : Fin (k + 2)) (ht : 0 < t.1), (par t ht).1 ≠ u.1) →
      ∀ (inst : Fintype (T.neighborSet (v u))), @Subgraph.degree V G T (v u) inst = 1 := by
    intro u hu hnoch
    apply degree_eq_one_of_unique_neighbor T (v u) (v (par u hu))
    intro z
    constructor
    · rintro (⟨t, ht, hvt, rfl⟩ | ⟨t, ht, rfl, hvp⟩)
      · have htu : t = u := hvinj hvt.symm; subst htu; rfl
      · exfalso; exact hnoch t ht (congrArg Fin.val (hvinj hvp.symm))
    · rintro rfl; left; exact ⟨u, hu, rfl, rfl⟩
  have hdeg1 := hdeg_no_child t1 (by simp [t1]; omega) (fun t ht => (hpar_not_leaf t ht).1)
  have hdeg2 := hdeg_no_child t2 (by simp [t2]; omega) (fun t ht => (hpar_not_leaf t ht).2.1)
  have hdeg3 := hdeg_no_child t3 (by simp [t3]) (fun t ht => (hpar_not_leaf t ht).2.2)
  let L4 : Finset V := ({t0, t1, t2, t3} : Finset (Fin (k + 2))).image v
  have hL4card : L4.card = 4 := by
    rw [Finset.card_image_of_injective _ hvinj]
    have h01 : t0 ≠ t1 := by intro h; have := congrArg Fin.val h; simp [t0, t1] at this; try omega
    have h02 : t0 ≠ t2 := by intro h; have := congrArg Fin.val h; simp [t0, t2] at this; try omega
    have h03 : t0 ≠ t3 := by intro h; have := congrArg Fin.val h; simp [t0, t3] at this; try omega
    have h12 : t1 ≠ t2 := by intro h; have := congrArg Fin.val h; simp [t1, t2] at this; try omega
    have h13 : t1 ≠ t3 := by intro h; have := congrArg Fin.val h; simp [t1, t3] at this; try omega
    have h23 : t2 ≠ t3 := by intro h; have := congrArg Fin.val h; simp [t2, t3] at this; try omega
    simp [h01, h02, h03, h12, h13, h23]
  have hsub : L4 ⊆ T.verts.toFinset.filter (fun x => T.degree x = 1) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter, Set.mem_toFinset]
    refine ⟨⟨t, rfl⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hdeg0 _
    · exact hdeg1 _
    · exact hdeg2 _
    · exact hdeg3 _
  have h4le : 4 ≤ (T.verts.toFinset.filter (fun x => T.degree x = 1)).card := by
    rw [← hL4card]; exact Finset.card_le_card hsub
  exact (Nat.cast_le.mpr h4le).trans (ls_ge_leaves_of_subtree G hG T hTree)

lemma four_le_Ls_case3 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {k : ℕ} (P : PathVec G k) {w : V} (hw : w ∉ Set.range P.f)
    {i j : ℕ} (hi3 : 3 ≤ i) (hik : i < k) (hj3 : 3 ≤ j) (hjk : j < k)
    (hiadj : G.Adj (P.f 0) (P.f ⟨i, by omega⟩))
    (hjadj : G.Adj w (P.f ⟨j, by omega⟩)) :
    (4 : ℝ) ≤ Ls G := by
  have hk4 : 4 ≤ k := by omega
  let v : Fin (k + 2) → V := fun t =>
    if h1 : t.1 ≤ k - 2 then P.f ⟨t.1 + 2, by omega⟩
    else if h2 : t.1 = k - 1 then P.f 0
    else if h3 : t.1 = k then P.f ⟨1, by omega⟩
    else w
  have hvinj : Function.Injective v := by
    intro a b hab
    dsimp only [v] at hab
    split_ifs at hab
    · have := congrArg Fin.val (P.inj hab); simp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val (P.inj hab); simp at this
    · have := congrArg Fin.val (P.inj hab); simp at this
    · exact absurd ⟨_, hab⟩ hw
    · have := congrArg Fin.val (P.inj hab); simp at this
    · exact Fin.ext (by omega)
    · have := congrArg Fin.val (P.inj hab); simp at this
    · exact absurd ⟨_, hab⟩ hw
    · have := congrArg Fin.val (P.inj hab); simp at this
    · have := congrArg Fin.val (P.inj hab); simp at this
    · exact Fin.ext (by omega)
    · exact absurd ⟨_, hab⟩ hw
    · exact absurd ⟨_, hab.symm⟩ hw
    · exact absurd ⟨_, hab.symm⟩ hw
    · exact absurd ⟨_, hab.symm⟩ hw
    · exact Fin.ext (by omega)
  let par : ∀ t : Fin (k + 2), 0 < t.1 → Fin (k + 2) := fun t _ =>
    if h1 : t.1 ≤ k - 2 then ⟨t.1 - 1, by omega⟩
    else if h2 : t.1 = k - 1 then ⟨i - 2, by omega⟩
    else if h3 : t.1 = k then ⟨k - 1, by omega⟩
    else ⟨j - 2, by omega⟩
  have hpar_lt : ∀ t (ht : 0 < t.1), (par t ht).1 < t.1 := by
    intro t ht; dsimp only [par]; split_ifs <;> dsimp <;> omega
  have hpar_adj : ∀ t (ht : 0 < t.1), G.Adj (v t) (v (par t ht)) := by
    intro t ht
    by_cases h1 : t.1 ≤ k - 2
    · have hp : par t ht = ⟨t.1 - 1, by omega⟩ := by dsimp only [par]; rw [dif_pos h1]
      rw [hp]
      have hv1 : v t = P.f ⟨t.1 + 2, by omega⟩ := by dsimp only [v]; rw [dif_pos h1]
      have hv2 : v ⟨t.1 - 1, by omega⟩ = P.f ⟨t.1 + 1, by omega⟩ := by
        dsimp only [v]
        have h1p : (⟨t.1 - 1, by omega⟩ : Fin (k + 2)).1 ≤ k - 2 := by dsimp; omega
        rw [dif_pos h1p]
        congr 1; exact Fin.ext (by change (t.1 - 1) + 2 = t.1 + 1; omega)
      rw [hv1, hv2]
      exact (P.adj ⟨t.1 + 1, by omega⟩).symm
    · by_cases h2 : t.1 = k - 1
      · have hp : par t ht = ⟨i - 2, by omega⟩ := by dsimp only [par]; rw [dif_neg h1, dif_pos h2]
        rw [hp]; dsimp only [v]
        have hip : i - 2 ≤ k - 2 := by omega
        rw [dif_neg h1, dif_pos h2, dif_pos hip]
        convert hiadj using 2; apply Fin.ext; simp; omega
      · by_cases h3 : t.1 = k
        · have hp : par t ht = ⟨k - 1, by omega⟩ := by
            dsimp only [par]; rw [dif_neg h1, dif_neg h2, dif_pos h3]
          rw [hp]; dsimp only [v]
          have hkp : ¬ (k - 1 ≤ k - 2) := by omega
          rw [dif_neg h1, dif_neg h2, dif_pos h3, dif_neg hkp, dif_pos rfl]
          exact (P.adj ⟨0, by omega⟩).symm
        · have hp : par t ht = ⟨j - 2, by omega⟩ := by
            dsimp only [par]; rw [dif_neg h1, dif_neg h2, dif_neg h3]
          rw [hp]; dsimp only [v]
          have hjp : j - 2 ≤ k - 2 := by omega
          rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos hjp]
          convert hjadj using 2; apply Fin.ext; simp; omega
  let T := parentSubgraph G (k + 1) v par hpar_adj
  have hTree : IsTree T.coe := isTree_parentSubgraph G (k + 1) v hvinj par hpar_lt hpar_adj
  let t0 : Fin (k + 2) := ⟨0, by omega⟩
  let t1 : Fin (k + 2) := ⟨k - 2, by omega⟩
  let t2 : Fin (k + 2) := ⟨k, by omega⟩
  let t3 : Fin (k + 2) := ⟨k + 1, by omega⟩
  have hpar_val : ∀ (t : Fin (k + 2)) (ht : 0 < t.1), (par t ht).1 = 0 ↔ t.1 = 1 := by
    intro t ht; dsimp only [par]; split_ifs <;> dsimp <;> omega
  have hpar_not_leaf : ∀ (t : Fin (k + 2)) (ht : 0 < t.1),
      (par t ht).1 ≠ k - 2 ∧ (par t ht).1 ≠ k ∧ (par t ht).1 ≠ k + 1 := by
    intro t ht; dsimp only [par]; split_ifs <;> dsimp <;> omega
  have hdeg0 : ∀ (inst : Fintype (T.neighborSet (v t0))), @Subgraph.degree V G T (v t0) inst = 1 := by
    apply degree_eq_one_of_unique_neighbor T (v t0) (v ⟨1, by omega⟩)
    intro z
    constructor
    · rintro (⟨t, ht, hvt, rfl⟩ | ⟨t, ht, rfl, hvp⟩)
      · have := congrArg Fin.val (hvinj hvt); simp [t0] at this; omega
      · have h0 : (par t ht).1 = 0 := by simpa [t0] using congrArg Fin.val (hvinj hvp.symm)
        have ht1 : t.1 = 1 := (hpar_val t ht).mp h0
        exact congrArg v (Fin.ext ht1)
    · rintro rfl
      right
      refine ⟨⟨1, by omega⟩, by simp, rfl, congrArg v (Fin.ext ?_)⟩
      have h1le : (1 : ℕ) ≤ k - 2 := by omega
      change (0 : ℕ) = (par ⟨1, by omega⟩ (by simp)).1
      dsimp only [par]
      rw [dif_pos h1le]
  have hdeg_no_child : ∀ (u : Fin (k + 2)) (hu : 0 < u.1),
      (∀ (t : Fin (k + 2)) (ht : 0 < t.1), (par t ht).1 ≠ u.1) →
      ∀ (inst : Fintype (T.neighborSet (v u))), @Subgraph.degree V G T (v u) inst = 1 := by
    intro u hu hnoch
    apply degree_eq_one_of_unique_neighbor T (v u) (v (par u hu))
    intro z
    constructor
    · rintro (⟨t, ht, hvt, rfl⟩ | ⟨t, ht, rfl, hvp⟩)
      · have htu : t = u := hvinj hvt.symm; subst htu; rfl
      · exfalso; exact hnoch t ht (congrArg Fin.val (hvinj hvp.symm))
    · rintro rfl; left; exact ⟨u, hu, rfl, rfl⟩
  have hdeg1 := hdeg_no_child t1 (by simp [t1]; omega) (fun t ht => (hpar_not_leaf t ht).1)
  have hdeg2 := hdeg_no_child t2 (by simp [t2]; omega) (fun t ht => (hpar_not_leaf t ht).2.1)
  have hdeg3 := hdeg_no_child t3 (by simp [t3]) (fun t ht => (hpar_not_leaf t ht).2.2)
  let L4 : Finset V := ({t0, t1, t2, t3} : Finset (Fin (k + 2))).image v
  have hL4card : L4.card = 4 := by
    rw [Finset.card_image_of_injective _ hvinj]
    have h01 : t0 ≠ t1 := by intro h; have := congrArg Fin.val h; simp [t0, t1] at this; try omega
    have h02 : t0 ≠ t2 := by intro h; have := congrArg Fin.val h; simp [t0, t2] at this; try omega
    have h03 : t0 ≠ t3 := by intro h; have := congrArg Fin.val h; simp [t0, t3] at this; try omega
    have h12 : t1 ≠ t2 := by intro h; have := congrArg Fin.val h; simp [t1, t2] at this; try omega
    have h13 : t1 ≠ t3 := by intro h; have := congrArg Fin.val h; simp [t1, t3] at this; try omega
    have h23 : t2 ≠ t3 := by intro h; have := congrArg Fin.val h; simp [t2, t3] at this; try omega
    simp [h01, h02, h03, h12, h13, h23]
  have hsub : L4 ⊆ T.verts.toFinset.filter (fun x => T.degree x = 1) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter, Set.mem_toFinset]
    refine ⟨⟨t, rfl⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hdeg0 _
    · exact hdeg1 _
    · exact hdeg2 _
    · exact hdeg3 _
  have h4le : 4 ≤ (T.verts.toFinset.filter (fun x => T.degree x = 1)).card := by
    rw [← hL4card]; exact Finset.card_le_card hsub
  exact (Nat.cast_le.mpr h4le).trans (ls_ge_leaves_of_subtree G hG T hTree)

/-! ## Complete 0-Sorry Theorem: WOWII #190 for `secondSmallestDegree G ≤ 2`! -/

lemma exists_other_neighbor (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v1 : V} (hdeg : 2 ≤ G.degree u) : ∃ v2 : V, G.Adj u v2 ∧ v2 ≠ v1 := by
  have hcard : 2 ≤ (G.neighborFinset u).card := by rwa [G.card_neighborFinset_eq_degree]
  have hne : ((G.neighborFinset u).erase v1).Nonempty := by
    rw [← Finset.card_pos]
    by_cases hv : v1 ∈ G.neighborFinset u
    · have := Finset.card_erase_of_mem hv; omega
    · rw [Finset.erase_eq_of_notMem hv]; omega
  obtain ⟨v2, hv2⟩ := hne
  rw [Finset.mem_erase, G.mem_neighborFinset] at hv2
  exact ⟨v2, hv2.2, hv2.1⟩

lemma four_le_Ls_of_m1_end_low (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (h_at_most_one : ∀ x y : V, x ≠ y → 2 ≤ G.degree x ∨ 2 ≤ G.degree y)
    {k : ℕ} (hk3 : 3 ≤ k) (P : PathVec G k) (hmax : ∀ k', PathVec G k' → k' ≤ k)
    {w : V} (hw : w ∉ Set.range P.f)
    (h1adj : G.Adj (P.f ⟨1, by omega⟩) w)
    (hdegk : ¬ (2 ≤ G.degree (P.f (Fin.last k)))) :
    (4 : ℝ) ≤ Ls G := by
  have hnot_ends : ¬ G.Adj (P.f 0) (P.f (Fin.last k)) :=
    max_path_not_adj_ends P hmax hw (by omega) (by omega) h1adj
  have hne0k : P.f 0 ≠ P.f (Fin.last k) := fun h => by
    have := congrArg Fin.val (P.inj h); simp [Fin.last] at this; omega
  have hdeg0 : 2 ≤ G.degree (P.f 0) := by
    rcases h_at_most_one (P.f 0) (P.f (Fin.last k)) hne0k with h0 | hk'
    · exact h0
    · exact absurd hk' hdegk
  have hnew_k : w ≠ P.f (Fin.last k) := fun h => hw ⟨Fin.last k, h.symm⟩
  have hdegw : 2 ≤ G.degree w := by
    rcases h_at_most_one w (P.f (Fin.last k)) hnew_k with hw' | hk'
    · exact hw'
    · exact absurd hk' hdegk
  let Pw : PathVec G k :=
    { f := fun t => if h0 : t.1 = 0 then w else P.f t
      inj := by
        intro a b hab
        dsimp only at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (ha.trans hb.symm)
        · exact absurd ⟨b, hab.symm⟩ hw
        · exact absurd ⟨a, hab⟩ hw
        · exact P.inj hab
      adj := fun t => by
        by_cases ht : t.1 = 0
        · simp only [Fin.val_castSucc, ht, ↓reduceDIte, Fin.val_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false]
          convert h1adj.symm using 2; apply Fin.ext; simp; omega
        · have hts : ¬ (t.1 + 1 = 0) := by omega
          simp only [Fin.val_castSucc, ht, ↓reduceDIte, Fin.val_succ, hts]
          exact P.adj t }
  obtain ⟨u2, hu2adj, hu2ne⟩ := exists_other_neighbor G (v1 := P.f ⟨1, by omega⟩) hdegw
  have hu2_in_Pw : u2 ∈ Set.range Pw.f := by
    by_contra hnot
    exact max_path_not_adj_outside_start Pw hmax hnot (by simpa [Pw] using hu2adj)
  obtain ⟨jFin, rfl⟩ := hu2_in_Pw
  have hj0 : jFin.1 ≠ 0 := by
    intro h0
    have : Pw.f jFin = w := by simp [Pw, h0]
    rw [this] at hu2adj; exact hu2adj.ne rfl
  have hPwf : Pw.f jFin = P.f jFin := by simp [Pw, hj0]
  rw [hPwf] at hu2adj hu2ne
  have hj1 : jFin.1 ≠ 1 := fun h => hu2ne (congrArg P.f (Fin.ext h))
  have hj2 : jFin.1 ≠ 2 := fun h =>
    max_path_not_adj_two_of_adj_one P hmax hw (by omega) h1adj
      (by convert hu2adj using 2; exact Fin.ext h.symm)
  have hjk : jFin.1 ≠ k := by
    intro h
    have hwf : G.Adj w (P.f (Fin.last k)) := by
      have : jFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rwa [← this]
    have hne_pw : P.f ⟨k - 1, by omega⟩ ≠ w := fun heq => hw ⟨⟨k - 1, by omega⟩, heq⟩
    have hadj_prev : G.Adj (P.f (Fin.last k)) (P.f ⟨k - 1, by omega⟩) := by
      have := (P.adj ⟨k - 1, by omega⟩).symm
      convert this using 2 <;> (apply Fin.ext; simp [Fin.last]; try omega)
    have hsub2 : ({P.f ⟨k - 1, by omega⟩, w} : Finset V) ⊆ G.neighborFinset (P.f (Fin.last k)) := by
      intro x hx
      rw [G.mem_neighborFinset]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hadj_prev
      · rw [Finset.mem_singleton.mp hx]; exact hwf.symm
    have h2le : 2 ≤ G.degree (P.f (Fin.last k)) := by
      rw [← G.card_neighborFinset_eq_degree, ← Finset.card_pair hne_pw]
      exact Finset.card_le_card hsub2
    exact hdegk h2le
  have hjlt_k1 : jFin.1 < k + 1 := jFin.2
  have hj3 : 3 ≤ jFin.1 := by omega
  have hjlt : jFin.1 < k := by omega
  obtain ⟨v2, hv2adj, hv2ne⟩ := exists_other_neighbor G (v1 := P.f ⟨1, by omega⟩) hdeg0
  have hv2_in : v2 ∈ Set.range P.f := by
    by_contra hnot
    exact max_path_not_adj_outside_start P hmax hnot hv2adj
  obtain ⟨iFin, rfl⟩ := hv2_in
  have hilt_k1 : iFin.1 < k + 1 := iFin.2
  have hi0 : iFin.1 ≠ 0 := fun h => hv2adj.ne (congrArg P.f (Fin.ext (by simpa using h.symm)))
  have hi1 : iFin.1 ≠ 1 := fun h => hv2ne (congrArg P.f (Fin.ext h))
  have hik : iFin.1 ≠ k := fun h => by
    have : iFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
    rw [this] at hv2adj; exact hnot_ends hv2adj
  have hi3 : 3 ≤ iFin.1 := by
    by_contra hlt3
    have hi_eq2 : iFin.1 = 2 := by omega
    have h02 : G.Adj (P.f 0) (P.f ⟨2, by omega⟩) := by
      have : iFin = ⟨2, by omega⟩ := Fin.ext hi_eq2
      rwa [← this]
    exact max_path_not_adj_zero_two P hmax hw hj3 (by omega) h1adj hu2adj h02
  exact four_le_Ls_case3 G hG P hw hi3 (by omega) hj3 hjlt hv2adj hu2adj

theorem conjecture190_of_s_eq_two [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hLs : (Ls G + 1) / 2 ≤ secondSmallestDegree G)
    (hs : secondSmallestDegree G = 2) :
    IsTraceable G := by
  have hLs_le3 : Ls G ≤ 3 := by
    have hsR : (secondSmallestDegree G : ℝ) = 2 := by exact_mod_cast hs
    linarith
  haveI : Nonempty V := hG.nonempty
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec G
  by_cases hfull : k + 1 = Fintype.card V
  · exact ⟨P.f 0, P.f (Fin.last k), PathVec.toWalkAux k P.f P.adj,
      P.isHamiltonian_of_card_eq hfull⟩
  · exfalso
    have hlt_card : k + 1 < Fintype.card V := by
      have hle := Fintype.card_le_of_injective P.f P.inj
      simp only [Fintype.card_fin] at hle; omega
    have hex_out : ∃ w : V, w ∉ Set.range P.f := by
      by_contra hall
      push Not at hall
      have := Fintype.card_of_bijective ⟨P.inj, hall⟩
      simp only [Fintype.card_fin] at this; omega
    obtain ⟨w0, hw0⟩ := hex_out
    let Q (ℓ : ℕ) : Prop :=
      ∃ i : Fin (k + 1), ∃ w : V, w ∉ Set.range P.f ∧ ∃ p : G.Walk (P.f i) w, p.length = ℓ
    have hQex : ∃ ℓ, Q ℓ := by
      obtain ⟨p⟩ := hG (P.f 0) w0
      exact ⟨p.length, 0, w0, hw0, p, rfl⟩
    let ℓ := Nat.find hQex
    obtain ⟨i0, w1, hw1, p1, hp1len⟩ := Nat.find_spec hQex
    have hQmin : ∀ ℓ' < ℓ, ¬ Q ℓ' := fun ℓ' hlt => Nat.find_min hQex hlt
    have hex_edge : ∃ m : Fin (k + 1), ∃ w : V, w ∉ Set.range P.f ∧ G.Adj (P.f m) w := by
      cases p1 with
      | nil => exact absurd ⟨i0, rfl⟩ hw1
      | @cons _ u _ hadj rest =>
        by_cases hu : u ∈ Set.range P.f
        · obtain ⟨ju, rfl⟩ := hu
          exfalso; exact hQmin rest.length (by simp at hp1len; omega) ⟨ju, w1, hw1, rest, rfl⟩
        · exact ⟨i0, u, hu, hadj⟩
    obtain ⟨mFin, w, hw, hmadj⟩ := hex_edge
    have hmlt_k1 : mFin.1 < k + 1 := mFin.2
    have hm1 : 1 ≤ mFin.1 := by
      by_contra h0
      have hm0 : mFin = 0 := Fin.ext (by change mFin.1 = 0; omega)
      rw [hm0] at hmadj
      exact max_path_not_adj_outside_start P hmax hw hmadj
    have hmk : mFin.1 < k := by
      by_contra hge
      have hmk_eq : mFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [hmk_eq] at hmadj
      have hrev_hw : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
      have hrev_adj : G.Adj (P.reverse.f 0) w := by rw [P.reverse_zero]; exact hmadj
      exact max_path_not_adj_outside_start P.reverse hmax hrev_hw hrev_adj
    have hnot_ends : ¬ G.Adj (P.f 0) (P.f (Fin.last k)) :=
      max_path_not_adj_ends P hmax hw hm1 hmk hmadj
    have h_at_most_one : ∀ x y : V, x ≠ y → 2 ≤ G.degree x ∨ 2 ≤ G.degree y := by
      intro x y hxy
      rcases branch_split_of_secondSmallestDegree G with hall | ⟨z, _, hrest⟩
      · left; rw [← hs]; exact hall x
      · by_cases hxz : x = z
        · right; rw [← hs]; exact hrest y (fun hyz => hxy (hxz.trans hyz.symm))
        · left; rw [← hs]; exact hrest x hxz
    have hstart_chord : 2 ≤ G.degree (P.f 0) →
        ∃ i : Fin (k + 1), 2 ≤ i.1 ∧ i.1 < k ∧ G.Adj (P.f 0) (P.f i) := by
      intro hdeg0
      obtain ⟨v2, hv2adj, hv2ne⟩ := exists_other_neighbor G (v1 := P.f ⟨1, by omega⟩) hdeg0
      have hv2_in : v2 ∈ Set.range P.f := by
        by_contra hnot
        exact max_path_not_adj_outside_start P hmax hnot hv2adj
      obtain ⟨iFin, rfl⟩ := hv2_in
      have hilt : iFin.1 < k + 1 := iFin.2
      have hi0 : iFin.1 ≠ 0 := fun h => hv2adj.ne (congrArg P.f (Fin.ext (by simpa using h.symm)))
      have hi1 : iFin.1 ≠ 1 := fun h => hv2ne (congrArg P.f (Fin.ext h))
      have hik : iFin.1 ≠ k := fun h => by
        have : iFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        rw [this] at hv2adj; exact hnot_ends hv2adj
      exact ⟨iFin, by omega, by omega, hv2adj⟩
    have hcase_end : 2 ≤ G.degree (P.f (Fin.last k)) → mFin.1 + 1 < k → (4 : ℝ) ≤ Ls G := by
      intro hdegk hmk2
      have hrev_hw : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
      have hrev_madj : G.Adj (P.reverse.f ⟨k - mFin.1, by omega⟩) w := by
        have : P.reverse.f ⟨k - mFin.1, by omega⟩ = P.f mFin := by
          simp only [PathVec.reverse]; congr 1; apply Fin.ext; simp [Fin.rev]; omega
        rw [this]; exact hmadj
      have hrev_not_ends : ¬ G.Adj (P.reverse.f 0) (P.reverse.f (Fin.last k)) :=
        max_path_not_adj_ends P.reverse hmax hrev_hw (by omega) (by omega) hrev_madj
      have hdeg_rev0 : 2 ≤ G.degree (P.reverse.f 0) := by rw [P.reverse_zero]; exact hdegk
      obtain ⟨v2, hv2adj, hv2ne⟩ :=
        exists_other_neighbor G (v1 := P.reverse.f ⟨1, by omega⟩) hdeg_rev0
      have hv2_in : v2 ∈ Set.range P.reverse.f := by
        by_contra hnot
        exact max_path_not_adj_outside_start P.reverse hmax hnot hv2adj
      obtain ⟨iFin, rfl⟩ := hv2_in
      have hilt : iFin.1 < k + 1 := iFin.2
      have hi0 : iFin.1 ≠ 0 := fun h => hv2adj.ne (congrArg P.reverse.f (Fin.ext (by simpa using h.symm)))
      have hi1 : iFin.1 ≠ 1 := fun h => hv2ne (congrArg P.reverse.f (Fin.ext h))
      have hik : iFin.1 ≠ k := fun h => by
        have : iFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        rw [this] at hv2adj; exact hrev_not_ends hv2adj
      exact four_le_Ls_case1 G hG P.reverse hrev_hw (m := k - mFin.1) (i := iFin.1)
        (by omega) (by omega) (by omega) (by omega) hrev_madj hv2adj
    by_cases hk2 : k = 2
    · have hdeg0_lt : ¬ (2 ≤ G.degree (P.f 0)) := by
        intro hdeg0; obtain ⟨i, hi2, hik, _⟩ := hstart_chord hdeg0; omega
      have hdeg2_lt : ¬ (2 ≤ G.degree (P.f (Fin.last k))) := by
        intro hdeg2
        have hdeg_rev0 : 2 ≤ G.degree (P.reverse.f 0) := by rw [P.reverse_zero]; exact hdeg2
        obtain ⟨v2, hv2adj, hv2ne⟩ :=
          exists_other_neighbor G (v1 := P.reverse.f ⟨1, by omega⟩) hdeg_rev0
        have hv2_in : v2 ∈ Set.range P.reverse.f := by
          by_contra hnot
          exact max_path_not_adj_outside_start P.reverse hmax hnot hv2adj
        obtain ⟨iFin, rfl⟩ := hv2_in
        have hilt : iFin.1 < k + 1 := iFin.2
        have hi0 : iFin.1 ≠ 0 := fun h => hv2adj.ne (congrArg P.reverse.f (Fin.ext (by simpa using h.symm)))
        have hi1 : iFin.1 ≠ 1 := fun h => hv2ne (congrArg P.reverse.f (Fin.ext h))
        have hi2 : iFin.1 = 2 := by omega
        have heq : P.reverse.f iFin = P.f 0 := by
          simp only [PathVec.reverse]; congr 1; apply Fin.ext; simp [Fin.rev]; omega
        rw [heq, P.reverse_zero] at hv2adj
        exact hnot_ends hv2adj.symm
      have hne02 : P.f 0 ≠ P.f (Fin.last k) := fun h => by
        have := congrArg Fin.val (P.inj h); simp [Fin.last] at this; omega
      rcases h_at_most_one (P.f 0) (P.f (Fin.last k)) hne02 with h0 | h2
      · exact hdeg0_lt h0
      · exact hdeg2_lt h2
    · have hk3 : 3 ≤ k := by omega
      have hne0k : P.f 0 ≠ P.f (Fin.last k) := fun h => by
        have := congrArg Fin.val (P.inj h); simp [Fin.last] at this; omega
      by_cases hm_eq1 : mFin.1 = 1
      · by_cases hdegk : 2 ≤ G.degree (P.f (Fin.last k))
        · have h4 := hcase_end hdegk (by omega); linarith
        · have h1adj : G.Adj (P.f ⟨1, by omega⟩) w := by
            convert hmadj using 2; exact Fin.ext hm_eq1.symm
          have h4 := four_le_Ls_of_m1_end_low G hG h_at_most_one hk3 P hmax hw h1adj hdegk
          linarith
      · by_cases hdeg0 : 2 ≤ G.degree (P.f 0)
        · obtain ⟨iFin, hi2, hik, hiadj⟩ := hstart_chord hdeg0
          have h4 := four_le_Ls_case1 G hG P hw (m := mFin.1) (i := iFin.1)
            (by omega) hmk hi2 hik hmadj hiadj
          linarith
        · have hdegk : 2 ≤ G.degree (P.f (Fin.last k)) := by
            rcases h_at_most_one (P.f 0) (P.f (Fin.last k)) hne0k with h0 | hk'
            · exact absurd h0 hdeg0
            · exact hk'
          by_cases hm_end : mFin.1 + 1 < k
          · have h4 := hcase_end hdegk hm_end; linarith
          · have hrev_hw : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
            have hrev_1adj : G.Adj (P.reverse.f ⟨1, by omega⟩) w := by
              have : P.reverse.f ⟨1, by omega⟩ = P.f mFin := by
                simp only [PathVec.reverse]; congr 1; apply Fin.ext; simp [Fin.rev]; omega
              rw [this]; exact hmadj
            have hdeg_revk : ¬ (2 ≤ G.degree (P.reverse.f (Fin.last k))) := by
              rw [P.reverse_last]; exact hdeg0
            have h4 := four_le_Ls_of_m1_end_low G hG h_at_most_one hk3 P.reverse hmax hrev_hw hrev_1adj hdeg_revk
            linarith

/-- **WOWII #190 for ALL `secondSmallestDegree G ≤ 2`** (0 sorry, 0 custom axioms). -/
theorem conjecture190_of_s_le_two [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hLs : (Ls G + 1) / 2 ≤ secondSmallestDegree G)
    (hs : secondSmallestDegree G ≤ 2) :
    IsTraceable G := by
  by_cases h1 : secondSmallestDegree G ≤ 1
  · exact conjecture190_of_s_le_one G hG hLs h1
  · exact conjecture190_of_s_eq_two G hG hLs (by omega)

end WOWII190
