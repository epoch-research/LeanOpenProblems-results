import Submission.CommonDegree
import Submission.CurveLinearity

/-! # Common cone apices on two affine prime curves

The pair estimate is taken on the original function field of the second curve.
Only the first generic point is placed in an algebraic closure.
-/

namespace Erdos1083.PrimeCurveCones

open MvPolynomial Module NormField StationarySecant CurveCones

universe u
variable {k : Type u} [Field k]

/-- The intrinsic affine dimension one gives transcendence degree one for
    the actual fraction field, by any finite projection. -/
theorem trdeg_funcField_of_dim_one [Infinite k] (I : Ideal (P k)) [I.IsPrime]
    (hdim : Affine.dim k I = 1) : Algebra.trdeg k (funcField k I) = 1 := by
  obtain ⟨r, _, c, hc⟩ := exists_projection I
  have hr : r = 1 := (hc.quot_dim I).symm.trans hdim
  subst r
  simpa using hc.basis.lift_cardinalMk_eq_trdeg.symm

/-- If the Hilbert function of an affine curve were at most `n+1`
    everywhere, then `1` itself would be an admissible upper coefficient. -/
theorem hilbert_not_line_of_degree (I : Ideal (P k)) (hdim : Affine.dim k I = 1)
    (hdeg : 1 < Affine.degree I) : ¬ ∀ n, finrank k (BaseChange.filt I n) ≤ n + 1 := by
  intro h
  apply hdeg.not_ge
  apply Nat.sInf_le (s := {d | Affine.Upper I d})
  intro n
  rw [hdim, Nat.choose_one_right, one_mul]
  exact h n

/-- A finite set of common apices of nonplane irreducible cones on two prime
    curves. The only sheet-count input is the two-apex estimate on `fracCoord k J`. -/
theorem card_common_of_pair [IsAlgClosed k] [CharZero k] (I J : Ideal (P k))
    [I.IsPrime] [J.IsPrime] (hIdim : Affine.dim k I = 1) (hJdim : Affine.dim k J = 1)
    (hIdeg : 1 < Affine.degree I) (hJdeg : 1 < Affine.degree J)
    {h : ℕ} (A : Finset (V k))
    (cones : ∀ a ∈ A, ∃ F : P k, Irreducible F ∧ F.IsHomogeneous F.totalDegree ∧
      1 < F.totalDegree ∧ F.totalDegree ≤ h ∧ centered a F ∈ I ∧ centered a F ∈ J)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Affine.degree J ≤ h *
      (sheets (fracCoord k J) a + sheets (fracCoord k J) b))
    (hsep : I ≠ J ∨ 4*h ≤ Affine.degree J) : A.card ≤ 1 + 4*h*(2*h-1) := by
  let K := AlgebraicClosure (funcField k I)
  let x : V K := algebraMap (funcField k I) K ∘ fracCoord k I
  let y := fracCoord k J
  have hkerI : CurveGeneric.baseIdeal k x = I :=
    sheetKernel k I (IsScalarTower.toAlgHom k (funcField k I) K)
  have hkerJ : CurveGeneric.baseIdeal k y = J := Ideal.ext fun _ => fracCoord_eval_eq_zero k J _
  have hx : Nonlinear (k := k) x := nonlinear_of_hilbert_not_line x (by
    rw [hkerI]; exact hilbert_not_line_of_degree I hIdim hIdeg)
  have hy : Nonlinear (k := k) y := nonlinear_of_hilbert_not_line y (by
    rw [hkerJ]; exact hilbert_not_line_of_degree J hJdim hJdeg)
  have hdx : Algebra.trdeg k K = 1 := by
    rw [← trdeg_add_eq k (funcField k I), trdeg_funcField_of_dim_one I hIdim,
      trdeg_eq_zero, add_zero]
  apply CurveCones.card_common x y hx hy hdx (trdeg_funcField_of_dim_one J hJdim)
    (fracCoord_gen k J) (Nat.zero_lt_of_lt hJdeg) ?_ A ?_ hpair ?_
  · intro n
    rw [hkerJ]
    have hu := (Affine.hasDegree_of_prime J).upper n
    rw [hJdim, Nat.choose_one_right] at hu
    exact hu
  · intro a ha
    obtain ⟨F, hirr, hhom, hnonplane, hbound, hFI, hFJ⟩ := cones a ha
    refine ⟨⟨F, F.totalDegree, hnonplane, hbound, hirr, hhom, ?_, ?_⟩⟩
    · rw [← aeval_centered]
      change centered a F ∈ CurveGeneric.baseIdeal k x
      rwa [hkerI]
    · rw [← aeval_centered]
      change centered a F ∈ CurveGeneric.baseIdeal k y
      rwa [hkerJ]
  · rwa [hkerI, hkerJ]

end Erdos1083.PrimeCurveCones
