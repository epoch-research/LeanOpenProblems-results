import Submission.HN.ParentsIRS
import Submission.HN.FourierPhase

/-! Actual algebraic unit rotations over the positive right-endpoint grid,
and the Chebyshev polynomial for the balanced pair correlation. -/
namespace HNFormal
open HNAudit Polynomial ComplexConjugate
open Polynomial.Chebyshev hiding C
noncomputable section

/-- A concrete norm-one algebraic point over an algebraic `t ∈ [0,1]`. -/
theorem exists_moment_unit (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : (t:ℂ) ∈ A) :
    ∃ z : A, ‖(z:ℂ)‖=1 ∧ (z+z⁻¹)/2 = (⟨(t:ℂ),ha⟩ : A) ∧
      (z:ℂ) = ⟨t, Real.sqrt (1-t^2)⟩ := by
  let v := Real.sqrt (1-t^2)
  have hv : v^2 = 1-t^2 := Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1+t by linarith)])
  have root {z : ℂ} (h : z^2 ∈ A) : z ∈ A := mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow (n := 2) (by decide) (mem_algebraicClosure_iff.mp h))
  have hva : (v:ℂ) ∈ A := by
    apply root
    rw [← Complex.ofReal_pow, hv]; push_cast
    exact A.sub_mem A.one_mem (A.pow_mem ha 2)
  have hi : Complex.I ∈ A := root (by simp)
  let c : ℂ := ⟨t,v⟩
  have hc : ‖c‖ = 1 := by
    have : ‖c‖^2=1 := by rw [Complex.sq_norm]; change t*t+v*v=1; nlinarith
    nlinarith [norm_nonneg c]
  have hca : c ∈ A := by
    rw [show c=(t:ℂ)+(v:ℂ)*Complex.I by apply Complex.ext <;> simp [c]]
    exact A.add_mem ha (A.mul_mem hva hi)
  refine ⟨⟨c,hca⟩,hc,Subtype.ext ?_,rfl⟩
  change (c+c⁻¹)/2=(t:ℂ)
  rw [Complex.inv_eq_conj hc, Complex.add_conj]; push_cast; change 2*(t:ℂ)/2=(t:ℂ); ring

/-- The grid convention agrees literally with `dyadic_poly_cancel_integral`. -/
def momentGrid (m r : ℕ) : A := ((r:A)+1)/2^m

/-- The same right endpoint as a real number. -/
def momentGridReal (m r : ℕ) : ℝ := ((r:ℝ)+1)/2^m

lemma exists_dyadic_moment_unit (m r : ℕ) (hr : r < 2^m) :
    ∃ z : A, (‖(z:ℂ)‖=1 ∧ (z+z⁻¹)/2 = momentGrid m r) ∧
      (z:ℂ) = ⟨momentGridReal m r, Real.sqrt (1-(momentGridReal m r)^2)⟩ := by
  let t : ℝ := ((r:ℝ)+1)/2^m
  have hc : ((momentGrid m r : A):ℂ)=(t:ℂ) := by
    change ((r:ℂ)+1)/2^m = (((r:ℝ)+1)/2^m : ℝ); push_cast; rfl
  have ht : t ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (Nat.succ_le_of_lt hr)
  have ha : (t:ℂ) ∈ A := hc ▸ (momentGrid m r).property
  obtain ⟨z,hz,he,hex⟩ := exists_moment_unit t (by dsimp [t]; positivity) ht ha
  exact ⟨z,⟨hz,he.trans (Subtype.ext hc.symm)⟩,hex⟩

/-- Choose independently at each grid site; no measurable selection in `t` is used. -/
def momentUnit (m r : ℕ) : A :=
  if hr : r < 2^m then (exists_dyadic_moment_unit m r hr).choose else 1

lemma momentUnit_spec {m r : ℕ} (hr : r < 2^m) :
    ‖((momentUnit m r : A):ℂ)‖=1 ∧
    (momentUnit m r + (momentUnit m r)⁻¹)/2 = momentGrid m r := by
  simpa only [momentUnit, dif_pos hr] using (exists_dyadic_moment_unit m r hr).choose_spec.1

/-- The selected rotation is exactly `t + i √(1−t²)`, including at the endpoint `t=1`. -/
lemma momentUnit_coe {m r : ℕ} (hr : r < 2^m) :
    ((momentUnit m r : A):ℂ) = ⟨momentGridReal m r, Real.sqrt (1-(momentGridReal m r)^2)⟩ := by
  simpa only [momentUnit, dif_pos hr] using (exists_dyadic_moment_unit m r hr).choose_spec.2

/-- Stored index `j` represents the paper's index `j+1`. -/
def momentSite (x z : A) (j : ℕ) : A := x*z^((2:ℤ)*((j:ℤ)+1))

/-- Argument of the `p,q` entry after expanding a squared pair sum. -/
def momentArg (x z : A) (p q : ℕ × ℕ) : A :=
  (momentSite x z p.1 + momentSite x z p.2) - (momentSite x z q.1 + momentSite x z q.2)

/-- Polynomial remaining after the rotation is removed *under the character integral*. -/
def momentPoly (x : A) (p q : ℕ × ℕ) : A[X] :=
  C (2*x) * (T A ((p.1:ℤ)-p.2) - T A ((q.1:ℤ)-q.2))

theorem momentArg_chebyshev (x z : A) (hz : z ≠ 0) (p q : ℕ × ℕ)
    (he : p.1+p.2=q.1+q.2) :
    momentArg x z p q = (momentPoly x p q).eval ((z+z⁻¹)/2) *
      z^(((p.1:ℤ)+1)+((p.2:ℤ)+1)) := by
  have hh := HNAuditPhase.balanced_phase z hz ((p.1:ℤ)+1) ((p.2:ℤ)+1)
    ((q.1:ℤ)+1) ((q.2:ℤ)+1) (by omega)
  simp only [add_sub_add_right_eq_sub] at hh
  simp only [momentArg, momentSite, momentPoly, eval_mul, eval_C]
  linear_combination x * hh

theorem momentPoly_pos {x : A} (hx : x ≠ 0) {p q : ℕ × ℕ} (he : p.1+p.2=q.1+q.2)
    (hne : ¬(q=p ∨ q=p.swap)) : 0 < (momentPoly x p q).natDegree := by
  rw [momentPoly, natDegree_C_mul (mul_ne_zero (by norm_num) hx)]
  apply HNAuditPhase.balanced_phase_nonconstant (hs := by omega)
  rintro (⟨h1,h2⟩|⟨h1,h2⟩)
  · exact hne (.inl (Prod.ext (by omega) (by omega)))
  · exact hne (.inr (Prod.ext (by change q.1=p.2; omega) (by change q.2=p.1; omega)))

end
end HNFormal
