import Submission.Decomposition713
import Submission.LeafPeeling

/-!
# Unrestricted disjoint-sum decomposition

The summands in this file may contain isolated vertices (or be empty).
Padding arbitrary forbidden graphs is not always safe; instead, we use their
2-cores to prove monotonicity up to an explicit linear additive term.  Copies
are ordinary, not necessarily induced, subgraphs.  This module does not import
the 713 specification.
-/

open SimpleGraph Filter Asymptotics Topology

namespace UniversalComponents713

universe u v

open scoped Classical in
/-- Extremal numbers of an arbitrary fixed graph are monotone up to a uniform
linear error, even in the presence of isolated vertices. -/
theorem extremal_almost_monotone {U : Type u} [Fintype U] (J : SimpleGraph U)
    {m n : ℕ} (hmn : m ≤ n) :
    extremalNumber m J ≤ extremalNumber n J +
      (Fintype.card U * (Fintype.card U - 2)) * n := by
  classical
  obtain ⟨S, C, hS, hC, hbound⟩ := LeafPeeling.exists_two_core_extremal_bound J
  have hneigh : ∀ a : S, ∃ b : S, (J.induce S).Adj a b := by
    intro a
    apply ((J.induce S).degree_pos_iff_exists_adj a).mp
    have ha := hS.1 a
    omega
  have hmono := OrbitAgeComponents.extremal_mono_of_no_isolates
    (J.induce S) hneigh hmn
  change extremalNumber m (J.induce S) ≤ extremalNumber n (J.induce S) at hmono
  have hlo := LeafPeeling.two_core_extremal_bounds J S hS m
  have hup := LeafPeeling.two_core_extremal_bounds J S hS n
  have hlin := Nat.mul_le_mul_left (Fintype.card U * (Fintype.card U - 2)) hmn
  omega

open scoped Classical in
/-- Uniform max-plus-linear bounds for arbitrary finite summands; no
no-isolates hypothesis and no lower bound on the host order are needed. -/
theorem disjoint_sum_linear_bounds {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (J : SimpleGraph W) (n : ℕ) :
    max (extremalNumber n F) (extremalNumber n J) ≤ extremalNumber n (F ⊕g J) ∧
    extremalNumber n (F ⊕g J) ≤ max (extremalNumber n F) (extremalNumber n J) +
      (Fintype.card U + Fintype.card W * (Fintype.card W - 2)) * n := by
  classical
  have htop := OrbitAgeComponents.extremal_sum_upper F J n
  have hmono := extremal_almost_monotone J (Nat.sub_le n (Fintype.card U))
  constructor
  · exact OrbitAgeComponents.extremal_sum_lower F J n
  · rw [Nat.add_mul]
    omega

open scoped Classical in
/-- A disjoint sum of arbitrary finite graphs has a sharp superlinear power
law exactly when the maximum of the two component extremal functions has it,
with the same exponent and coefficient. -/
theorem disjoint_sum_power_iff_max {U : Type u} {W : Type v}
    [Fintype U] [Fintype W] (F : SimpleGraph U) (J : SimpleGraph W)
    {a c : ℝ} (ha : 1 < a) (hc : 0 < c) :
    IsEquivalent atTop (fun n : ℕ => (extremalNumber n (F ⊕g J) : ℝ))
        (fun n => c * (n : ℝ) ^ a) ↔
    IsEquivalent atTop
        (fun n : ℕ => ((max (extremalNumber n F) (extremalNumber n J) : ℕ) : ℝ))
        (fun n => c * (n : ℝ) ^ a) := by
  exact OrbitAgeComponents.power_iff_of_linear_gap
    (fun n => max (extremalNumber n F) (extremalNumber n J))
    (fun n => extremalNumber n (F ⊕g J))
    (Fintype.card U + Fintype.card W * (Fintype.card W - 2))
    (disjoint_sum_linear_bounds F J) ha hc

end UniversalComponents713

#print axioms UniversalComponents713.extremal_almost_monotone
#print axioms UniversalComponents713.disjoint_sum_linear_bounds
#print axioms UniversalComponents713.disjoint_sum_power_iff_max
