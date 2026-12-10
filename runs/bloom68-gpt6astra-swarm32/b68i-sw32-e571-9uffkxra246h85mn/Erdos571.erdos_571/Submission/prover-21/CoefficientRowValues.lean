import Submission.CoefficientRows

/-! Coefficient-row equations for a monomial expansion, without choosing polynomials. -/

namespace Erdos571.CoefficientRows

/-- A block row paired with an arbitrary coefficient vector is the usual
monomial-expansion value. This is definitionally the value used by rooted-copy fibers. -/
theorem systemRows_pairing_value {σ K L J κ : Type*}
    [Finite σ] [Field K] [Field L] [Algebra K L]
    (x : J → σ → K) (d : ℕ) [Fintype (MonomialIndex σ d)]
    (c : κ × MonomialIndex σ d → L) (a : κ) (j : J) :
    Finsupp.linearCombination K c (blockRows κ (polynomialRows x d) (a, j)) =
      ∑ m : MonomialIndex σ d,
        c (a, m) * m.val.prod (fun v n => algebraMap K L (x j v) ^ n) := by
  classical
  rw [blockRows_pairing, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp)]
  simp [Algebra.smul_def, map_finsuppProd, map_pow, mul_comm]

/-- Independent coefficient equations and their vanishing follow directly from
vanishing monomial expansions at sufficiently few distinct affine points. -/
theorem exists_independent_systemRows_of_values_zero {σ K L J κ : Type*}
    [Finite σ] [Field K] [Field L] [Algebra K L] [Fintype J]
    (x : J → σ → K) (hx : Function.Injective x) (d : ℕ)
    [Fintype (MonomialIndex σ d)] (hd : Fintype.card J - 1 ≤ d)
    (c : κ × MonomialIndex σ d → L)
    (hz : ∀ a j, ∑ m : MonomialIndex σ d,
      c (a, m) * m.val.prod (fun v n => algebraMap K L (x j v) ^ n) = 0) :
    ∃ r : (κ × J) → (κ × MonomialIndex σ d →₀ K),
      LinearIndependent K r ∧ ∀ e, Finsupp.linearCombination K c (r e) = 0 := by
  refine ⟨blockRows κ (polynomialRows x d), systemRows_linearIndependent x hx d hd, ?_⟩
  rintro ⟨a, j⟩
  rw [systemRows_pairing_value]
  exact hz a j

end Erdos571.CoefficientRows
