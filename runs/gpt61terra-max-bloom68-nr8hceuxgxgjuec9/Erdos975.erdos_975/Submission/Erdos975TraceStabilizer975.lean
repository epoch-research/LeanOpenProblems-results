import Mathlib

/-!
A trace-hyperplane stabilizer calculation relevant to a proposed unit/ergodic
approach to Erdős 975.  This is a finite-dimensional algebraic statement,
not a proof of any divisor-sum asymptotic.
-/

namespace Erdos975TraceStabilizer975

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  [FiniteDimensional k K] [Algebra.IsSeparable k K]

/-- The trace is nonzero for a finite separable field extension. -/
theorem trace_ne_zero : Algebra.trace k K ≠ 0 := by
  have hn := (traceForm_nondegenerate k K).1 (1 : K)
  intro hz
  have h1 : (1 : K) = 0 := by
    apply hn
    intro x
    simp only [Algebra.traceForm_apply, one_mul, hz, LinearMap.zero_apply]
  exact one_ne_zero h1

/-- Multiplication preserves the trace-zero hyperplane if and only if the
    multiplier belongs to the base field.  No hypothesis on the characteristic
    or on the trace of `1` is needed. -/
theorem trace_zero_multiplier_iff (u : K) :
    (∀ v : K, Algebra.trace k K v = 0 → Algebra.trace k K (u * v) = 0) ↔
      ∃ c : k, algebraMap k K c = u := by
  constructor
  · intro h
    have hsurj : Function.Surjective (Algebra.trace k K) :=
      LinearMap.surjective_of_ne_zero (trace_ne_zero (k := k) (K := K))
    obtain ⟨z, hz⟩ := hsurj 1
    let c : k := Algebra.trace k K (u * z)
    have hux : ∀ x : K, Algebra.trace k K (u * x) =
        Algebra.trace k K x * c := by
      intro x
      have hv : Algebra.trace k K (x - (Algebra.trace k K x) • z) = 0 := by
        simp [hz, LinearMap.map_sub, smul_eq_mul]
      have hh := h (x - (Algebra.trace k K x) • z) hv
      rw [mul_sub, Algebra.mul_smul_comm, LinearMap.map_sub, LinearMap.map_smul] at hh
      exact sub_eq_zero.mp (by simpa [c, smul_eq_mul] using hh)
    have hu : u - c • (1 : K) = 0 := by
      apply (traceForm_nondegenerate k K).1
      intro x
      rw [Algebra.traceForm_apply, sub_mul, Algebra.smul_mul_assoc, one_mul,
        LinearMap.map_sub, LinearMap.map_smul, hux]
      simp [smul_eq_mul, mul_comm]
    refine ⟨c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact (sub_eq_zero.mp hu).symm
  · rintro ⟨c, rfl⟩ v hv
    rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul,
      LinearMap.map_smul, hv, smul_zero]

#print axioms trace_ne_zero
#print axioms trace_zero_multiplier_iff

end Erdos975TraceStabilizer975
