import WOWII190.DelZ_S5_14to17_NonTough

set_option maxHeartbeats 1000000

/-! # S5 k1 connectivity glue

Connect the two fibre CDSs `D0`, `D1` through the special vertices `u`, `z`.
-/
namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `{u} ∪ D0 ∪ D1` is connected when `u` is adjacent to a vertex of each fibre CDS. -/
lemma cds_connected_glue_s5 (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (D0 D1 : Finset V)
    (hD0 : IsConnectedSet G D0) (hD1 : IsConnectedSet G D1)
    (hu0 : ∃ d ∈ D0, G.Adj u d) (hu1 : ∃ d ∈ D1, G.Adj u d) :
    IsConnectedSet G (insert u (D0 ∪ D1)) := by
  rcases hu0 with ⟨d0, hd0, hud0⟩
  rcases hu1 with ⟨d1, hd1, hud1⟩
  have hD0u : IsConnectedSet G (insert u D0) := isConnectedSet_insert_of_adj G hD0 hd0 hud0
  have hglue := isConnectedSet_union_adj_s5 G hD0u hD1 (mem_insert_self u D0) hd1 hud1
  simpa [insert_union] using hglue

/-- `{u,z} ∪ D0 ∪ D1` is connected via the `d0—u—z—d1` chain (u~z). -/
lemma cds_connected_glue_uz_s5 (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (D0 D1 : Finset V)
    (hD0 : IsConnectedSet G D0) (hD1 : IsConnectedSet G D1)
    (hu0 : ∃ d ∈ D0, G.Adj u d) (hz1 : ∃ d ∈ D1, G.Adj z d) (huz : G.Adj u z) :
    IsConnectedSet G (insert u (insert z (D0 ∪ D1))) := by
  rcases hu0 with ⟨d0, hd0, hud0⟩
  rcases hz1 with ⟨d1, hd1, hzd1⟩
  have hD0u : IsConnectedSet G (insert u D0) := isConnectedSet_insert_of_adj G hD0 hd0 hud0
  have hD1z : IsConnectedSet G (insert z D1) := isConnectedSet_insert_of_adj G hD1 hd1 hzd1
  have hglue := isConnectedSet_union_adj_s5 G hD0u hD1z (mem_insert_self u D0) (mem_insert_self z D1) huz
  have heq : (insert u D0) ∪ (insert z D1) = insert u (insert z (D0 ∪ D1)) := by
    ext x; simp only [mem_union, mem_insert]; tauto
  simpa [heq] using hglue

end WOWII190
