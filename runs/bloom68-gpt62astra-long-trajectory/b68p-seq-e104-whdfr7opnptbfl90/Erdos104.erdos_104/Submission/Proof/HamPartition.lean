import Submission.Proof.HamPartitionList
import Submission.Proof.HamPartitionFactor
import Submission.Proof.HamPartitionSets

/-! # Discrete polynomial point partition in real coordinate space

Main interfaces (namespace `HamPartition`):
* `weighted_list_partition`: filtered **lists**, real weights, repetitions allowed;
* `finite_pool_partition`: a factor family and a certificate for a whole `Finset` of labels;
* `finite_pool_count`: the corresponding exact floor bound for cardinalities;
* `point_partition`: just the product polynomial, with a cap on every preconnected
  set off its wall;
* `finite_pool_factor`: arbitrary reduction factor `b`, not necessarily a `d`-th power;
* `polynomial_bisection`, `finite_sets_bisection`: one simultaneous cut in a specified
  coefficient subspace, for weights or for ordinary finite sets.

The degree bound is `4*d^2*r` and the bin count is at most `2^(d*clog 2 r) ≤ (2*r)^d`.
`pool_assignment` and `pool_mass_exact` account for the full input, including the wall.
No bound on wall mass or on the number of connected components is asserted.
-/
namespace HamPartition
noncomputable section
open MvPolynomial
open scoped Classical
variable {I : Type*} {d : ℕ}

/-- Direct polynomial readout, independent of a choice of connected-component indexing. -/
theorem point_partition (P : Finset I) (x : I → V d) (w : I → ℝ) (hw : ∀ i ∈ P, 0 ≤ w i)
    {r : ℕ} (hr : 0 < r) : ∃ W : Poly d, W ≠ 0 ∧ W.totalDegree ≤ 4*d^2*r ∧
      ∀ s : Set (V d), IsPreconnected s → (∀ z ∈ s, eval z W ≠ 0) →
        (∑ i ∈ P.filter (fun i => x i ∈ s), w i) ≤ (∑ i ∈ P, w i) / (r:ℝ)^d := by
  obtain ⟨f,h⟩ := finite_pool_partition P x w hw hr
  exact ⟨wall f,h.nonzero,h.degree,fun _ hs hn => by simpa using h.preconnected_cap hw hs hn⟩

/-- If the scale is real, rounding *up* preserves the requested occupancy cap. -/
theorem finite_pool_real_scale (P : Finset I) (x : I → V d) (w : I → ℝ) (hw : ∀ i ∈ P, 0 ≤ w i)
    {r : ℝ} (hr : 1 ≤ r) : ∃ f : Fin (steps d ⌈r⌉₊) → Poly d,
      wall f ≠ 0 ∧ ((wall f).totalDegree : ℝ) ≤ 8*(d:ℝ)^2*r ∧
      ∀ b, (∑ i ∈ leafPool P x f b, w i) ≤ (∑ i ∈ P, w i) / r^d := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨f,h⟩ := finite_pool_partition P x w hw (Nat.ceil_pos.mpr hr0)
  have hceil : (⌈r⌉₊:ℝ) ≤ 2*r := by have := Nat.ceil_lt_add_one (le_of_lt hr0); linarith
  refine ⟨f,h.nonzero,?_,fun b => (h.cap b).trans ?_⟩
  · calc
      _ ≤ 4*(d:ℝ)^2*(⌈r⌉₊:ℝ) := by exact_mod_cast h.degree
      _ ≤ 4*(d:ℝ)^2*(2*r) := by gcongr
      _ = _ := by ring
  · rw [Nat.cast_pow]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg hw) (pow_pos hr0 _) (pow_le_pow_left₀ hr0.le (Nat.le_ceil _) _)

end
end HamPartition
