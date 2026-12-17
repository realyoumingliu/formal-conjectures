import WOWII190.ChvatalErdos

/-!
# Chvátal–Erdős (path form) — `PathVec.ofIsPath` (`ChvatalErdos_Main.lean`, 0 sorry)

`PathVec.ofIsPath` lifts a simple path (`Walk` with `IsPath`) to a `PathVec` of the same
length; this is the missing primitive for the C-walk splice in `chvatal_erdos_traceable`.

The full `chvatal_erdos_traceable` dichotomy is assembled in a follow-up pass: it needs
the two C-walk splices (`P.f (i+1) ≁ P.f (j+1)` and `P.f (i+1) ∉ N(C)`), which now go
through `(C-walk).toPath ▸ PathVec.ofIsPath` + `take/drop/reverse/appendEdge/consHead`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lift a simple path (walk with `IsPath`) to a `PathVec` of the same length. -/
def PathVec.ofIsPath {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    PathVec G p.length where
  f i := p.getVert i.1
  inj i j hij := by
    have hnd : p.support.Nodup := hp.support_nodup
    have hi : i.1 < p.support.length := by rw [SimpleGraph.Walk.length_support]; exact i.2
    have hj : j.1 < p.support.length := by rw [SimpleGraph.Walk.length_support]; exact j.2
    have hgi : p.support[i.1]'hi = p.getVert i.1 :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.le_of_lt_succ i.2)).symm
    have hgj : p.support[j.1]'hj = p.getVert j.1 :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.le_of_lt_succ j.2)).symm
    have heq : p.support[i.1]'hi = p.support[j.1]'hj := hgi.trans (hij.trans hgj.symm)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  adj i := SimpleGraph.Walk.adj_getVert_succ p i.2

end WOWII190
