import Submission.Erdos86Proper

/-!
# Quantitative reduction to proper two-colourings

The unconditional Erdős 86 problem is open.  This file does not prove it.
Instead, it measures how many edges of an arbitrary graph `H` are absent from
an auxiliary proper cube subgraph `C`.  The proper-colouring density bound,
together with a finite-set cardinality inequality, bounds the density of `H`
by the proper bound plus this one-sided repair cost.

In particular, a graph whose density is at least `1/2 + ε` is eventually at
positive one-sided distance from every proper colouring.  As a separate,
explicitly conditional consequence, a uniform `o(1)` one-sided repair
hypothesis for C₄-free cube subgraphs would imply the Erdős 86 conclusion.
This uniform hypothesis is too strong: an explicit square-free construction
has density tending to `1/2` and empty-square fraction tending to `1/16`.
Any proper comparator must add at least `1/64 - o(1)` of the cube edges to
hit those empty squares, and the proper density bound then forces deletions
of at least `1/64 - o(1)` times the number of cube edges.  That construction
is not formalized in this file; the conditional theorem below is logically
valid but its hypothesis cannot be used as an unconditional repair step.
-/

open SimpleGraph Filter

namespace Erdos86Repair

/-- For finite vertex sets, the edges of `H` are accounted for by the edges
of `C` and those edges of `H` not in `C`.  No inclusion between `H` and `C`
is assumed, and edges added to `C` are not charged. -/
theorem edge_ncard_le_add_sdiff {V : Type*} [Finite V]
    (H C : SimpleGraph V) :
    H.edgeSet.ncard ≤ C.edgeSet.ncard + (H.edgeSet \ C.edgeSet).ncard := by
  classical
  simpa only [add_comm] using
    (Set.ncard_le_ncard_sdiff_add_ncard H.edgeSet C.edgeSet (Set.toFinite _))

/-- Normalized edge density is at most that of the comparator plus the
normalized number of edges present in `H` but not `C`.  This remains valid in
dimension zero under Lean's convention for division by zero. -/
theorem normalized_density_le_add_sdiff {n : ℕ}
    (H C : SimpleGraph (Fin n → Bool)) :
    (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) ≤
      (C.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) +
      ((H.edgeSet \ C.edgeSet).ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) := by
  have hcount : (H.edgeSet.ncard : ℝ) ≤
      (C.edgeSet.ncard : ℝ) + ((H.edgeSet \ C.edgeSet).ncard : ℝ) := by
    exact_mod_cast edge_ncard_le_add_sdiff H C
  have hden : (0 : ℝ) ≤ (n : ℝ) * 2 ^ (n - 1) := by positivity
  simpa only [add_div] using div_le_div_of_nonneg_right hcount hden

/-- Quantitative one-sided repair bound.  The comparator is a cube subgraph
with one to three edges on each two-face.  `H` may be any graph on the cube
vertices, so the conclusion applies in particular to every cube subgraph `H`.
The cost counts only edges that must be deleted from `H` to lie in `C`. -/
theorem proper_repair_density_bound {n : ℕ} (hn : 0 < n)
    (H C : SimpleGraph (Fin n → Bool)) (hC : C ≤ hypercube n)
    (hproper : Erdos86Proper.ProperFaces C) :
    (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) ≤
      1 / 2 + 1 / (2 * Real.sqrt (n : ℝ)) +
      ((H.edgeSet \ C.edgeSet).ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) := by
  have htransfer := normalized_density_le_add_sdiff H C
  have hbound := Erdos86Proper.proper_density_bound hn C hC hproper
  rw [Erdos86TwoThirds.edgeDensity_eq_normalized hn] at hbound
  linarith

/-- The same bound, stated in terms of C₄-freeness of both `C` and its
edge-complement relative to the cube. -/
theorem both_free_repair_density_bound {n : ℕ} (hn : 0 < n)
    (H C : SimpleGraph (Fin n → Bool)) (hC : C ≤ hypercube n)
    (hred : ¬ cycleGraph 4 ⊑ C)
    (hblue : ¬ cycleGraph 4 ⊑ ((hypercube n) \ C)) :
    (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) ≤
      1 / 2 + 1 / (2 * Real.sqrt (n : ℝ)) +
      ((H.edgeSet \ C.edgeSet).ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) :=
  proper_repair_density_bound hn H C hC (Erdos86Proper.properFaces_of_both_free C hred hblue)

/-- Equivalently, excess density forces a minimum one-sided repair cost. -/
theorem excess_density_le_repair_cost {n : ℕ} (hn : 0 < n)
    (H C : SimpleGraph (Fin n → Bool)) (hC : C ≤ hypercube n)
    (hproper : Erdos86Proper.ProperFaces C) :
    (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) -
      1 / 2 - 1 / (2 * Real.sqrt (n : ℝ)) ≤
      ((H.edgeSet \ C.edgeSet).ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) := by
  have h := proper_repair_density_bound hn H C hC hproper
  linarith

/-- Explicit dimension threshold: a graph of density at least `1/2 + ε`
has one-sided repair cost greater than `ε - η` as soon as
`n > (1/(2η))²`.  The slack `η` may be chosen arbitrarily small. -/
theorem dense_graphs_repair_cost_gt_of_large {n : ℕ} (ε η : ℝ) (hη : 0 < η)
    (hnlarge : (1 / (2 * η)) ^ 2 < (n : ℝ))
    (H C : SimpleGraph (Fin n → Bool)) (hC : C ≤ hypercube n)
    (hproper : Erdos86Proper.ProperFaces C)
    (hdense : 1 / 2 + ε ≤
      (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1))) :
    ε - η < ((H.edgeSet \ C.edgeSet).ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) := by
  have hnR : (0 : ℝ) < n := lt_of_le_of_lt (sq_nonneg _) hnlarge
  have hnpos : 0 < n := by exact_mod_cast hnR
  have hcorrection := Erdos86Proper.correction_lt η hη hnlarge
  have hbound := proper_repair_density_bound hnpos H C hC hproper
  linarith

/-- Uniformly over all `H` and proper `C`, the cost of repairing a graph with
density at least `1/2 + ε` is eventually greater than `ε - η`, for any
positive slack `η`. -/
theorem dense_graphs_eventually_repair_cost_gt_sub (ε η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ H C : SimpleGraph (Fin n → Bool),
      C ≤ hypercube n → Erdos86Proper.ProperFaces C →
      1 / 2 + ε ≤ (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) →
      ε - η < ((H.edgeSet \ C.edgeSet).ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 / (2 * η)) ^ 2)
  filter_upwards [eventually_ge_atTop m] with n hn H C hC hproper hdense
  have hnmR : (m : ℝ) ≤ n := by exact_mod_cast hn
  exact dense_graphs_repair_cost_gt_of_large ε η hη (lt_of_lt_of_le hm hnmR)
    H C hC hproper hdense

/-- Uniformly in `H` and `C`, a graph with density at least `1/2 + ε`
requires deletion of more than `ε/2` times the number of cube edges before
it can be contained in any proper cube subgraph. -/
theorem dense_graphs_eventually_far_from_proper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H C : SimpleGraph (Fin n → Bool),
      C ≤ hypercube n → Erdos86Proper.ProperFaces C →
      1 / 2 + ε ≤ (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) →
      ε / 2 < ((H.edgeSet \ C.edgeSet).ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) := by
  have hε2 : 0 < ε / 2 := by linarith
  filter_upwards [dense_graphs_eventually_repair_cost_gt_sub ε (ε / 2) hε2] with
    n hfar H C hC hproper hdense
  have hcost := hfar H C hC hproper hdense
  linarith

/-- An additional, unproved uniform repairability hypothesis.  For every
positive `δ`, every sufficiently high-dimensional C₄-free cube subgraph is
contained in some proper cube subgraph after deleting at most a `δ` fraction
of the cube edges.  The comparator may also add edges; they are not charged. -/
def AsymptoticSquareFreeRepairability : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n → ¬ cycleGraph 4 ⊑ H →
      ∃ C : SimpleGraph (Fin n → Bool),
        C ≤ hypercube n ∧ Erdos86Proper.ProperFaces C ∧
        ((H.edgeSet \ C.edgeSet).ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) ≤ δ

/-- Conditional reduction: the additional uniform repairability hypothesis
would imply the usual asymptotic Erdős 86 conclusion.  The hypothesis itself
is not established in this file. -/
theorem erdos86_of_asymptotic_repairability
    (hrepair : AsymptoticSquareFreeRepairability) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ H : SimpleGraph (Fin n → Bool),
        H ≤ hypercube n →
        (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
        cycleGraph 4 ⊑ H := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  filter_upwards [dense_graphs_eventually_far_from_proper ε hε,
    hrepair (ε / 2) hε2, eventually_gt_atTop (0 : ℕ)] with n hfar hrep hn H hH hsize
  classical
  by_contra hfree
  obtain ⟨C, hC, hproper, hcost⟩ := hrep H hH hfree
  have hdenpos : (0 : ℝ) < (n : ℝ) * 2 ^ (n - 1) := by positivity
  have hdense : 1 / 2 + ε ≤ (H.edgeSet.ncard : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) := by
    apply (le_div_iff₀ hdenpos).2
    simpa only [mul_assoc] using hsize
  have hlarge := hfar H C hC hproper hdense
  linarith

#print axioms edge_ncard_le_add_sdiff
#print axioms normalized_density_le_add_sdiff
#print axioms proper_repair_density_bound
#print axioms both_free_repair_density_bound
#print axioms excess_density_le_repair_cost
#print axioms dense_graphs_repair_cost_gt_of_large
#print axioms dense_graphs_eventually_repair_cost_gt_sub
#print axioms dense_graphs_eventually_far_from_proper
#print axioms erdos86_of_asymptotic_repairability

end Erdos86Repair
