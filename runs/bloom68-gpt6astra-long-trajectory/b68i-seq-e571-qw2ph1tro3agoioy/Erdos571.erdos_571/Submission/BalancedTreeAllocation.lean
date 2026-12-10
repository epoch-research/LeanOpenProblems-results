import Submission.AlgebraicLowerUnion

/-!
# Integer edge allocations imply all-subset balance

An allocation is supported on the nonroot endpoints of each actual unordered
edge. If each nonroot receives `|E|` units and each edge sends at most `|U|`,
summing over any set of nonroots proves `Union.Balanced`. In particular, the
argument does not reduce arbitrary subsets to intervals.
-/

set_option autoImplicit false

namespace Erdos571.BalancedTree

open SimpleGraph
open AlgebraicLower.Union

open scoped Classical in
/-- The number of incident edge indices is the number of distinct incident
unordered edges, when the indices enumerate the actual edge set bijectively. -/
theorem card_incident_indices {R U E : Type*} [Fintype U] [Fintype E]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (e : E ≃ F.edgeSet) (S : Finset U) :
    (Finset.univ.filter (fun i : E => ∃ u ∈ S, Sum.inr u ∈ (e i).val)).card =
      (incidentEdges F S).card := by
  classical
  apply Finset.card_bij (fun i _ => (e i).val)
  · intro i hi
    exact (mem_incidentEdges F S _).mpr ⟨mem_edgeFinset.mpr (e i).property,
      (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact e.injective (Subtype.ext hij)
  · intro d hd
    obtain ⟨hedge, hS⟩ := (mem_incidentEdges F S _).mp hd
    let d' : F.edgeSet := ⟨d, mem_edgeFinset.mp hedge⟩
    refine ⟨e.symm d', ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]
      exact hS
    · exact congrArg Subtype.val (e.apply_symm_apply d')

/-- A finite integer allocation certificate proves balance for **every**
nonroot subset. `E` enumerates actual edges, not oriented or repeated edges. -/
theorem balanced_of_allocation {R U E : Type*} [Fintype U] [Fintype E]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (e : E ≃ F.edgeSet) (w : E → U → ℕ)
    (hvertex : ∀ u, ∑ i, w i u = F.edgeFinset.card)
    (hedge : ∀ i, ∑ u, w i u ≤ Fintype.card U)
    (hsupport : ∀ i u, w i u ≠ 0 → Sum.inr u ∈ (e i).val) :
    Balanced F := by
  classical
  intro S
  let I : Finset E := Finset.univ.filter (fun i => ∃ u ∈ S, Sum.inr u ∈ (e i).val)
  have hzero (i : E) (hi : i ∉ I) : ∑ u ∈ S, w i u = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hsupport i u h⟩)
  have hsum (i : E) : ∑ u ∈ S, w i u ≤ Fintype.card U :=
    (Finset.sum_le_univ_sum_of_nonneg (s := S) (fun _ => Nat.zero_le _)).trans (hedge i)
  calc
    F.edgeFinset.card * S.card = ∑ u ∈ S, ∑ i, w i u := by
      simp only [hvertex, Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_comm _ _
    _ = ∑ i, ∑ u ∈ S, w i u := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ u ∈ S, w i u := by
      symm
      apply Finset.sum_subset (Finset.subset_univ I)
      intro i _ hi
      exact hzero i hi
    _ ≤ ∑ _i ∈ I, Fintype.card U := Finset.sum_le_sum (fun i _ => hsum i)
    _ = Fintype.card U * (incidentEdges F S).card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change I.card * Fintype.card U = _
      rw [show I.card = (incidentEdges F S).card from card_incident_indices F e S]
      exact Nat.mul_comm _ _

end Erdos571.BalancedTree
