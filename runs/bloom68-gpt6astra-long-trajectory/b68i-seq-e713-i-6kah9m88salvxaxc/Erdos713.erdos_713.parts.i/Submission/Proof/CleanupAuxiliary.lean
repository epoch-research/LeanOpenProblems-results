import Submission.Proof.CleanupForcing
import Submission.Proof.CleanupMasks

/-! # Degree-capped auxiliary and finite actual cleanup endpoints
These are finite upstream APIs. The full uniform bounded-ball epsilon cleanup
assembly is intentionally not asserted in this module.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset Fintype
namespace Cleanup
universe u v
noncomputable section
open scoped Classical
variable {α : Type u} {ι : Type v} [Fintype α] [Fintype ι]

/-- The auxiliary real cap uses the ORIGINAL physical order, including isolates. -/
theorem support_degree_real_cap (J : SimpleGraph α) (S : ι → Finset α) (K μ : ℕ)
    (hK : ∀ i, (S i).card ≤ K) (hμ : ∀ x, (incidence S x).card ≤ μ)
    (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ x, (J.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card α)) (i : ι) :
    ((supportGraph J S).degree i : ℝ) ≤
      ((K : ℝ) * μ * D) * Real.sqrt (Fintype.card α) := by
  have hb : ((supportGraph J S).degree i : ℝ) ≤ ∑ x ∈ S i, (J.degree x : ℝ) * μ := by
    exact_mod_cast support_degree_le_sum J S μ hμ i
  calc
    _ ≤ ∑ x ∈ S i, (J.degree x : ℝ) * μ := hb
    _ ≤ ∑ _x ∈ S i, (D * Real.sqrt (Fintype.card α)) * μ := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_right (hd x) (by positivity)
    _ = ((S i).card : ℝ) * ((D * Real.sqrt (Fintype.card α)) * μ) := by simp
    _ ≤ (K : ℝ) * ((D * Real.sqrt (Fintype.card α)) * μ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hK i) (by positivity)
    _ = _ := by ring

/-- The exact `K Δ(J)` cap for a globally disjoint physical family. -/
theorem disjoint_support_maxDegree_le (J : SimpleGraph α) (S : ι → Finset α) (K : ℕ)
    (hK : ∀ i, (S i).card ≤ K)
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) :
    (supportGraph J S).maxDegree ≤ K * J.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  exact disjoint_support_degree_le J S K J.maxDegree hK hS (J.degree_le_maxDegree)

/-- An actual finite cleanup, with the pair count charged rather than assumed
small. Every selected block is emptied by physical edge deletion on the
unchanged carrier; the original maximum degree can only decrease. -/
theorem finite_block_deletion (J : SimpleGraph α) (S : ι → Finset α)
    (E : Finset (ι × ι)) (K : ℕ) (hK : ∀ i, (S i).card ≤ K) :
    ∃ (J' : SimpleGraph α) (C : Finset (Sym2 α)),
      C ⊆ J.edgeFinset ∧ J' = J.deleteEdges C ∧ J' ≤ J ∧
      C.card ≤ K^2 * E.card ∧ J'.maxDegree ≤ J.maxDegree ∧
      (∀ v, J.degree v = 0 → J'.degree v = 0) ∧
      (∀ i j, (i,j) ∈ E → ∀ x ∈ S i, ∀ y ∈ S j, ¬ J'.Adj x y) := by
  let C := blockCut J S E
  let J' := J.deleteEdges C
  let : DecidableRel J'.Adj := fun _ _ => Classical.propDecidable _
  have hle : J' ≤ J := J.deleteEdges_le C
  have hdeg : ∀ v, J'.degree v ≤ J.degree v := fun _ => SimpleGraph.degree_le_of_le hle
  refine ⟨J', C, blockCut_subset J S E, rfl, hle, blockCut_card J S E K hK, ?_, ?_, ?_⟩
  · exact SimpleGraph.maxDegree_le_of_forall_degree_le J' J.maxDegree
      (fun v => (hdeg v).trans (J.degree_le_maxDegree v))
  · intro v hv
    have := hdeg v
    omega
  · intro i j hij x hx y hy
    exact blockCut_kills J S E i j hij x y hx hy

end
end Cleanup
