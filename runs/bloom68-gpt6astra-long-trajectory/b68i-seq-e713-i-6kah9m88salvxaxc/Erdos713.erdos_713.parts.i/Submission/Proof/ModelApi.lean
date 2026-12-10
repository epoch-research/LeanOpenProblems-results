import Submission.Proof.Finite713Extensions
import Submission.Proof.BoundaryCriterionDepFanoWeakPairMoments
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Declaration-level, verbatim R98 API slices. See api_slices.json.
No source-specific pruning, polarity, or model-existence theorem is imported. -/
noncomputable section
namespace Finite713
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable
variable {V W : Type*} [Fintype V]

/-- The clone coordinate multiplies the actual vertex count, including isolates. -/
theorem blowup_vertexcard (n : ℕ) : Fintype.card (V × Fin n) = Fintype.card V * n := by
  simp

/-- Every neighbor has an arbitrary independent clone coordinate. -/
theorem blowup_degree (B : SimpleGraph V) (n : ℕ) (v : V × Fin n) :
    (blowup B n).degree v = B.degree v.1 * n := by
  let e : (blowup B n).neighborSet v ≃ B.neighborSet v.1 × Fin n :=
    { toFun := fun w => (⟨w.val.1, w.property⟩, w.val.2)
      invFun := fun w => ⟨(w.1.val,w.2), w.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_prod, Fintype.card_fin, card_neighborSet_eq_degree]
    using Fintype.card_congr e

/-- Exact edge count of an ordinary independent-clone blow-up. -/
theorem blowup_edgecard (B : SimpleGraph V) (n : ℕ) :
    (blowup B n).edgeFinset.card = n^2 * B.edgeFinset.card := by
  have h := (blowup B n).sum_degrees_eq_twice_card_edges
  simp only [blowup_degree, Fintype.sum_prod_type] at h
  change (∑ x : V, ∑ _ : Fin n, B.degree x * n) =
    2 * (blowup B n).edgeFinset.card at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have hsum : (∑ x : V, n * (B.degree x * n)) = n^2 * (∑ x : V, B.degree x) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  rw [hsum, B.sum_degrees_eq_twice_card_edges] at h
  nlinarith

variable [Fintype W]

/-- An actual spanning subgraph of the host is isomorphic to the FULL ordinary
3-blow-up of B. In particular all clone-pair edges, not just a selected subset,
are present. The model and host have the same vertex type, including isolates. -/
structure SpanningThreeModel (G : SimpleGraph W) (B : SimpleGraph V) where
  graph : SimpleGraph W
  le_host : graph ≤ G
  iso : blowup B 3 ≃g graph

namespace SpanningThreeModel
variable {G : SimpleGraph W} {B : SimpleGraph V} (M : SpanningThreeModel G B)
include M

lemma host_card : Fintype.card W = 3 * Fintype.card V := by
  have h := Fintype.card_congr M.iso.toEquiv
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using h.symm

lemma edgecard : M.graph.edgeFinset.card = 9 * B.edgeFinset.card := by
  rw [← M.iso.card_edgeFinset_eq, blowup_edgecard]
  norm_num
/-- The exact full blow-up is itself a zero-edit spanning model. -/
def self (B : SimpleGraph V) : SpanningThreeModel (blowup B 3) B :=
  ⟨blowup B 3, le_rfl, SimpleGraph.Iso.refl⟩

end SpanningThreeModel
namespace R87

/-- The off-grid base order is EXACTLY the one used by R22's off_grid_excess. -/
def offBaseOrder (j : ℕ) : ℕ := 9 * 4^j

/-- Corresponding full-three host order. -/
def offOrder (j : ℕ) : ℕ := 27 * 4^j

lemma offOrder_eq (j : ℕ) : offOrder j = 3 * offBaseOrder j := by
  unfold offOrder offBaseOrder
  ring
/-- Exact real-power normalization; `3/2` is a real exponent throughout. -/
lemma nat_three_halves (n : ℕ) :
    (n : ℝ)^(3/2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
  rw [show (3/2 : ℝ) = 1 + (1/2 : ℝ) by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

end R87
end Finite713
