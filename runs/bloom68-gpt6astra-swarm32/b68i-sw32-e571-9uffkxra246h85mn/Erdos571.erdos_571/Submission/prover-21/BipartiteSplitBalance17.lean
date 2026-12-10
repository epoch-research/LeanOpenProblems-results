import Submission.BalancedUnion
import Submission.BipartiteSplit17

/-! Balance certificates are invariant under bijective relabeling, including color splitting. -/

open Finset SimpleGraph

namespace Erdos571.BalancedUnion

variable {V W : Type*}

open scoped Classical in
/-- Pull a rooted balance certificate back through any equivalence of vertex types. -/
theorem HasDensity.comap_equiv [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {a b : ℕ} {G : SimpleGraph W} {R : Set W}
    (h : HasDensity a b R.toFinset univ G.edgeFinset) (e : V ≃ W) :
    HasDensity a b (e ⁻¹' R).toFinset univ (G.comap e).edgeFinset := by
  classical
  have hs := h.map e.symm.toEmbedding
  have hroots : R.toFinset.map e.symm.toEmbedding = (e ⁻¹' R).toFinset := by
    ext v
    simp only [mem_map, Set.mem_toFinset, Equiv.toEmbedding_apply, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, hv⟩
      have hew : w = e v := by simpa using congrArg e hv
      exact hew ▸ hw
    · intro hv
      exact ⟨e v, hv, e.symm_apply_apply v⟩
  have hedges : G.edgeFinset.map e.symm.toEmbedding.sym2Map = (G.comap e).edgeFinset := by
    have heq := SimpleGraph.map_symm G e
    have hh := (SimpleGraph.edgeFinset_map e.symm.toEmbedding G).symm
    convert hh using 1
    ext z
    simp only [SimpleGraph.mem_edgeFinset]
    exact Iff.of_eq (congrArg (fun H : SimpleGraph V => z ∈ H.edgeSet) heq.symm)
  simpa only [hroots, Finset.map_univ_equiv, hedges] using hs

end Erdos571.BalancedUnion

namespace Erdos571.BipartiteSplit

variable {V : Type*}

open scoped Classical in
/-- The explicit color-class graph has exactly the same rooted balance certificate. -/
theorem hasDensity [Fintype V] (G : SimpleGraph V) (R : Set V) (c : V → Fin 2)
    {a b : ℕ} (h : BalancedUnion.HasDensity a b R.toFinset univ G.edgeFinset) :
    BalancedUnion.HasDensity a b (roots R c).toFinset univ (graph G c).edgeFinset := by
  exact h.comap_equiv (equiv c)

end Erdos571.BipartiteSplit

