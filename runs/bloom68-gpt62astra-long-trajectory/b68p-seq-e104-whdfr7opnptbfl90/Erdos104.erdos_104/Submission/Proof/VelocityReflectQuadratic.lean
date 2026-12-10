import Submission.Proof.VelocityReflectBase

/-! # Quadratic fields and strict physical expansion -/
namespace Audit104.VelocityReflect
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate Classical

def quad (A B E : ℂ) : ℂ[X] := C A * X^2 + C B * X + C E
def qval (A B E s : ℂ) := A*s^2+B*s+E
def lin (A B s : ℂ) := 2*A*s+B

def RigidTest (A B E s a : ℂ) : Prop := a = qval A B E s + conj A ∧ (lin A B s).re = 0

theorem quad_of_degree {p : ℂ[X]} (hp : p.natDegree ≤ 2) :
    p = quad (p.coeff 2) (p.coeff 1) (p.coeff 0) := by
  have h := p.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  simpa only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
    quad, add_comm, add_left_comm, add_assoc] using h

@[simp] theorem reflectedBase_X (s : ℂ) : reflectedBase s X = mob s := by simp [reflectedBase]

/-- Compare the constant and linear coefficients after translating to `u=z-s`
and multiplying the Laurent identity by `u²`. -/
theorem MeanLaw.rigid {A B E s a : ℂ} (h : MeanLaw (inc (quad A B E)) s a) : RigidTest A B E s a := by
  have htrans : Transcendental ℂ (gap s) := by
    intro e; apply RatFunc.transcendental_X (K := ℂ)
    simpa only [gap, RatFunc.algebraMap_eq_C, c, sub_add_cancel] using
      (e.isIntegral.add (isIntegral_algebraMap (A := K) (x := s))).isAlgebraic
  let P : ℂ[X] := C (qval A B E s + conj A - a) + C (conj (lin A B s) + lin A B s)*X +
    C (conj (qval A B E s) + A - conj a)*X^2
  have hP : P = 0 := by
    apply transcendental_iff_injective.mp htrans
    simp only [P, map_add, map_mul, map_pow, aeval_C, aeval_X, map_zero, qval, lin,
      map_sub, map_ofNat, RatFunc.algebraMap_eq_C]
    unfold MeanLaw at h
    rw [reflectRat_inc] at h
    simp only [quad, map_add, map_mul, map_pow, reflectedBase_C, reflectedBase_X,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C] at h
    rw [show RatFunc.X = gap s + c s by simp [gap], mob] at h
    field_simp [gap_ne s] at h
    linear_combination h
  have h0 := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hP
  have h1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hP
  simp only [P, coeff_add, coeff_C, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_zero] at h0 h1
  norm_num at h0 h1
  constructor
  · linear_combination -h0
  · have := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at this; linarith

/-- Two points satisfying this test have *zero*, not positive, radial derivative. -/
theorem rigid_radial {A B E x y a b : ℂ} (hx : RigidTest A B E x a) (hy : RigidTest A B E y b) :
    ((a-b)*conj (x-y)).re = 0 := by
  have he : a-b = (A*(x+y)+B)*(x-y) := by rw [hx.1, hy.1]; unfold qval; ring
  have hd : (A*(x+y)+B).re = 0 := by
    have h := congrArg Complex.re (show 2*(A*(x+y)+B) = lin A B x + lin A B y by unfold lin; ring)
    simp only [Complex.add_re, hx.2, hy.2, add_zero, two_mul] at h
    simpa using h
  rw [he, mul_assoc, Complex.mul_conj, Complex.mul_re]; simp [hd]

theorem rigid_card {S : Finset ℂ} {vel : ℂ → ℂ} (hx : Expands vel S) (A B E : ℂ) :
    (S.filter (fun s ↦ RigidTest A B E s (vel s))).card ≤ 1 := by
  classical
  apply card_le_one_iff.mpr
  intro x y h₁ h₂; obtain ⟨hxS,h₁⟩ := mem_filter.mp h₁; obtain ⟨hyS,h₂⟩ := mem_filter.mp h₂
  by_contra hn
  exact (hx _ hxS _ hyS hn).ne' (rigid_radial h₁ h₂)

end
end Audit104.VelocityReflect
