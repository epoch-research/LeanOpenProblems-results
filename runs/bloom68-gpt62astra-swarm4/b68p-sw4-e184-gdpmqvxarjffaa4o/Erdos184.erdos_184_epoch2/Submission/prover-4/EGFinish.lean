import Submission.EGConvert
import Submission.EGTransfer

/-! # From a linear cost bound on natural-number vertices to the graph decomposition bound -/

open Filter SimpleGraph

namespace EG

open scoped Classical in
/-- A uniform support-cost bound on `ℕ` gives the graph decomposition bound with `f n = C * n`. -/
theorem erdos_184_of_nat_cost_bound
    (hc : ∃ C : ℕ, ∀ E : Finset (Sym2 ℕ), simple E → cost E ≤ C * (verts E).card) :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, CycleOrEdge H.coe) ∧
        IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨fun n ↦ (C : ℝ) * (n : ℝ), Asymptotics.isBigO_const_mul_self _ _ _, ?_⟩
  intro V _ _ G
  obtain ⟨D, hg, hd, hcard⟩ := decomposition_card_cost G
  refine ⟨D, hg, hd, ?_⟩
  have hs : simple G.edgeFinset := fun _ h ↦ G.irrefl (mem_edgeFinset.mp h)
  change (D.card : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hcard.le.trans (uniform_of_nat C hC G.edgeFinset hs)

end EG
