import Submission.BitBags
import Submission.Assembly

/-! The elementary `n log n` bound using the bipartite case. -/

open SimpleGraph Erdos184.Partition
namespace Erdos184.BitBags

/-- On one ambient type, any uniform bound for bipartite graphs gives a bound larger by a
factor `log₂ n + 1` for an arbitrary graph. -/
theorem cost_log2_of_bipartite {V : Type*} [Fintype V] (G : SimpleGraph V) {b : ℕ}
    (hb : ∀ Q : SimpleGraph V, Q.IsBipartite → CostLE Q b) :
    CostLE G (((Fintype.card V).log2 + 1) * b) := by
  classical
  obtain ⟨Q,hQ,hdis,hcover⟩ := exists_log2_layers G
  let f (i) := SimpleGraph.Hom.ofLE (hQ i).1
  have heq (i) : Sym2.map (f i) '' (Q i).edgeSet = (Q i).edgeSet := by
    change Sym2.map id '' _ = _
    simp
  have h := CostLE.assemble Finset.univ Q f (fun _ _ ↦ Function.injective_id) (fun _ ↦ b)
    (by intro i _ j _ hij; simpa only [heq] using hdis hij)
    (by intro e he; rw [← hcover] at he; obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
        exact ⟨i,Finset.mem_univ _,(heq i).symm ▸ hi⟩)
    (fun i _ ↦ hb _ (hQ i).2)
  simpa using h

end Erdos184.BitBags
