import Submission.Erdos672FourCubicSUnitBarrier
import Submission.Erdos672FourCubicGenusTwoExact
/-!
# A cubic-field elliptic quotient of the mixed cubic case

The genus-two curve `v² = 81u⁶ - 60u³ + 4` has an elliptic quotient over
`K = ℚ(∛6)`.  With `α = ∛6/3`, the map is
`X = -(16/3) αu/(u+α)²`, `Y = -(16/27) v/(u+α)³`, and the target is
`Y² = X³ + 9X² + 32X + 256/9`.

The map is reversible on a rational parameter `u`.  In particular, if an
arbitrary `Y : K` exists at that `X`, the inverse expression has square in `ℚ`
and is itself rational: `[K : ℚ] = 3`, so its norm gives a rational square
root.  This yields an *exact equivalence* between the length-four cubic
specification and the absence of a restricted elliptic point.  No rank,
torsion, Chabauty, or emptiness assertion is proved in this file.
-/
namespace Erdos672FourCubicCubicFieldElliptic
open Polynomial Erdos672FourCubicSUnitBarrier
set_option maxHeartbeats 1000000

/-- The sextic genus-two curve maps over a cubic field to a fixed elliptic
curve. The statement is algebraic; no rank or point classification is used. -/
theorem sextic_to_elliptic {K : Type*} [Field K] [CharZero K] (a u v : K)
    (ha : 9*a^3=2) (hden : u+a ≠ 0)
    (hcurve : v^2=81*u^6-60*u^3+4) :
    let x := -(16:K)/3 * a*u/(u+a)^2
    let y := -(16:K)/27 * v/(u+a)^3
    y^2=x^3+9*x^2+32*x+256/9 := by
  have ha6 : 81*a^6=4 := by linear_combination (9*a^3+2)*ha
  have ha3u : 270*a^3*u^3=60*u^3 := by linear_combination (30*u^3)*ha
  have hbase : 81*a^6-270*a^3*u^3+81*u^6-v^2=0 := by
    linear_combination ha6-ha3u-hcurve
  dsimp
  field_simp
  linear_combination -(62208:K)*hbase


noncomputable def cubeSixPoly : Polynomial ℚ := X^3-C 6

theorem cubeSixPoly_irreducible : Irreducible cubeSixPoly := by
  exact X_pow_sub_C_irreducible_of_prime Nat.prime_three no_cube_six

instance cubeSixPoly_irreducible_fact : Fact (Irreducible cubeSixPoly) := ⟨cubeSixPoly_irreducible⟩

abbrev CubicField := AdjoinRoot cubeSixPoly
noncomputable def cubicRootSix : CubicField := AdjoinRoot.root cubeSixPoly
noncomputable def alpha : CubicField := cubicRootSix/3

theorem cubicRootSix_cubed : cubicRootSix^3=6 := by
  have hh := AdjoinRoot.eval₂_root cubeSixPoly
  change eval₂ (AdjoinRoot.of cubeSixPoly) (AdjoinRoot.root cubeSixPoly)
    (X^3-C 6)=0 at hh
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] at hh
  have hval : (AdjoinRoot.of cubeSixPoly) (6:ℚ)=(6:CubicField) := map_ofNat _ 6
  rw [hval] at hh
  exact sub_eq_zero.mp hh

theorem alpha_cubed : 9*alpha^3=2 := by
  dsimp [alpha]
  have h := cubicRootSix_cubed
  linear_combination (1/3:CubicField)*h

/-- A rational input can never give a pole: the needed cube root is not rational. -/
theorem rational_denominator_ne_zero {K : Type*} [Field K] [CharZero K]
    (a : K) (ha : 9*a^3=2) (u : ℚ) :
    (algebraMap ℚ K) u+a ≠ 0 := by
  intro h
  have haeq : a= -(algebraMap ℚ K) u := by linear_combination h
  have hroot : (9:ℚ)*(-u)^3=2 := by
    apply (algebraMap ℚ K).injective
    simp only [map_mul,map_pow,map_neg,map_ofNat]
    rw [←haeq]
    exact ha
  have h6 : (3*(-u))^3=6 := by nlinarith only [hroot]
  exact no_cube_six (3*(-u)) h6

noncomputable def ellipticX (u : ℚ) : CubicField :=
  -(16:CubicField)/3 * alpha*((algebraMap ℚ CubicField) u)/
    (((algebraMap ℚ CubicField) u)+alpha)^2
noncomputable def ellipticY (u v : ℚ) : CubicField :=
  -(16:CubicField)/27 * ((algebraMap ℚ CubicField) v)/
    (((algebraMap ℚ CubicField) u)+alpha)^3

/-- Every rational affine point of the genus-two curve gives a point on the
fixed elliptic curve over `Q(cuberoot(6))`. -/
theorem rational_sextic_point_maps_to_cubic_elliptic (u v : ℚ)
    (h : v^2=81*u^6-60*u^3+4) :
    (ellipticY u v)^2=(ellipticX u)^3+9*(ellipticX u)^2+
      32*(ellipticX u)+256/9 := by
  have hden : (algebraMap ℚ CubicField) u+alpha ≠ 0 :=
    rational_denominator_ne_zero alpha alpha_cubed u
  have hh := congrArg (algebraMap ℚ CubicField) h
  simp only [map_pow,map_add,map_sub,map_mul,map_ofNat] at hh
  exact sextic_to_elliptic alpha ((algebraMap ℚ CubicField) u)
    ((algebraMap ℚ CubicField) v) alpha_cubed hden hh

#print axioms cubeSixPoly_irreducible
#print axioms alpha_cubed
#print axioms rational_sextic_point_maps_to_cubic_elliptic

noncomputable def mappedEllipticCurve (K : Type*) [Field K] [CharZero K] : WeierstrassCurve K :=
  ⟨0,9,0,32,256/9⟩

theorem mappedEllipticCurve_discriminant (K : Type*) [Field K] [CharZero K] :
    (mappedEllipticCurve K).Δ= -(262144:K)/3 := by
  dsimp [mappedEllipticCurve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  field_simp
  ring

instance mappedEllipticCurve_isElliptic (K : Type*) [Field K] [CharZero K] :
    (mappedEllipticCurve K).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  rw [mappedEllipticCurve_discriminant]
  exact div_ne_zero (neg_ne_zero.mpr (by norm_num)) (by norm_num)

noncomputable def ellipticImagePoint (u v : ℚ)
    (h : v^2=81*u^6-60*u^3+4) : (mappedEllipticCurve CubicField).toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (by
    rw [WeierstrassCurve.Affine.equation_iff]
    simpa [mappedEllipticCurve] using rational_sextic_point_maps_to_cubic_elliptic u v h)

#print axioms mappedEllipticCurve_discriminant
#print axioms ellipticImagePoint

/-- The algebraic map is reversible on rational affine inputs; the nonzero
factor `u+a` is essential. -/
theorem elliptic_to_sextic {K : Type*} [Field K] [CharZero K] (a u v : K)
    (ha : 9*a^3=2) (hden : u+a ≠ 0)
    (he : (-(16:K)/27*v/(u+a)^3)^2 =
      (-(16:K)/3*a*u/(u+a)^2)^3 + 9*(-(16:K)/3*a*u/(u+a)^2)^2 +
      32*(-(16:K)/3*a*u/(u+a)^2)+256/9) :
    v^2=81*u^6-60*u^3+4 := by
  have ha6 : 81*a^6=4 := by linear_combination (9*a^3+2)*ha
  have ha3u : 270*a^3*u^3=60*u^3 := by linear_combination (30*u^3)*ha
  field_simp at he
  linear_combination (1/62208:K)*he+ha6-ha3u

theorem rational_sextic_iff_cubic_elliptic (u v : ℚ) :
    (v^2=81*u^6-60*u^3+4) ↔
      (ellipticY u v)^2=(ellipticX u)^3+9*(ellipticX u)^2+
        32*(ellipticX u)+256/9 := by
  constructor
  · exact rational_sextic_point_maps_to_cubic_elliptic u v
  · intro h
    have hden : (algebraMap ℚ CubicField) u+alpha ≠ 0 :=
      rational_denominator_ne_zero alpha alpha_cubed u
    have hk := elliptic_to_sextic alpha ((algebraMap ℚ CubicField) u)
      ((algebraMap ℚ CubicField) v) alpha_cubed hden h
    apply (algebraMap ℚ CubicField).injective
    simpa only [map_pow,map_add,map_sub,map_mul,map_ofNat] using hk

/-- The cubic-field elliptic condition retains the exact primitive and
positive rational-parameter constraints. It is not a rank-zero assertion. -/
def RestrictedCubicEllipticPoint : Prop :=
  ∃ A B : ℕ,
    0 < A ∧ 0 < B ∧ ¬ 2 ∣ A ∧ A.Coprime B ∧ ¬ 3 ∣ B ∧
    27*A^3 < 2*B^3 ∧ ∃ v : ℚ,
      (ellipticY ((A:ℚ)/(B:ℚ)) v)^2=
        (ellipticX ((A:ℚ)/(B:ℚ)))^3+9*(ellipticX ((A:ℚ)/(B:ℚ)))^2+
          32*(ellipticX ((A:ℚ)/(B:ℚ)))+256/9

theorem restricted_cubic_elliptic_iff_genus_two :
    RestrictedCubicEllipticPoint ↔
      Erdos672FourCubicGenusTwoExact.RestrictedPositiveGenusTwoPoint := by
  unfold RestrictedCubicEllipticPoint
    Erdos672FourCubicGenusTwoExact.RestrictedPositiveGenusTwoPoint
  simp only [← rational_sextic_iff_cubic_elliptic]

theorem erdos672_four_cubed_iff_no_restricted_cubic_elliptic :
    Erdos672.Erdos672With 4 3 ↔ ¬ RestrictedCubicEllipticPoint := by
  rw [Erdos672FourCubicGenusTwoExact.erdos672_four_cubed_iff_no_restricted_genus_two]
  exact not_congr restricted_cubic_elliptic_iff_genus_two.symm

#print axioms elliptic_to_sextic
#print axioms rational_sextic_iff_cubic_elliptic
#print axioms restricted_cubic_elliptic_iff_genus_two
#print axioms erdos672_four_cubed_iff_no_restricted_cubic_elliptic

/-- The chosen irreducible pure cubic field has degree exactly three. -/
theorem cubicField_finrank : Module.finrank ℚ CubicField=3 := by
  rw [(AdjoinRoot.powerBasis cubeSixPoly_irreducible.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim]
  simp [cubeSixPoly]

/-- An element of this odd-degree cubic extension whose square is rational is
itself rational.  This uses the norm, not a classification of the field. -/
theorem square_in_cubicField_of_rational_is_rational (z : CubicField) (q : ℚ)
    (hz : z^2=(algebraMap ℚ CubicField) q) :
    ∃ r : ℚ, z=(algebraMap ℚ CubicField) r := by
  have hnorm : (Algebra.norm ℚ z)^2=q^3 := by
    calc
      _ = Algebra.norm ℚ (z^2) := (map_pow (Algebra.norm ℚ) z 2).symm
      _ = Algebra.norm ℚ ((algebraMap ℚ CubicField) q) := by rw [hz]
      _ = q^3 := by rw [Algebra.norm_algebraMap,cubicField_finrank]
  by_cases hq : q=0
  · subst q
    have hz0 : z=0 := by
      by_contra h
      apply (pow_ne_zero 2 h)
      simpa using hz
    refine ⟨0,?_⟩
    simpa using hz0
  · let r : ℚ := (Algebra.norm ℚ z)/q
    have hr : r^2=q := by
      dsimp [r]
      field_simp
      nlinarith only [hnorm]
    have heq : z^2=((algebraMap ℚ CubicField) r)^2 := by
      rw [←map_pow,hr]
      exact hz
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp heq with h | h
    · exact ⟨r,h⟩
    · exact ⟨-r,by simpa using h⟩

/-- On the cubic-field elliptic quotient, requiring the parameter `u` to be
rational already forces the corresponding sextic square root to be rational. -/
theorem rational_sextic_exists_iff_cubic_elliptic_y_exists (u : ℚ) :
    (∃ v : ℚ, v^2=81*u^6-60*u^3+4) ↔
      ∃ y : CubicField, y^2=(ellipticX u)^3+9*(ellipticX u)^2+
        32*(ellipticX u)+256/9 := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨ellipticY u v,rational_sextic_point_maps_to_cubic_elliptic u v hv⟩
  · rintro ⟨y,hy⟩
    let U : CubicField := (algebraMap ℚ CubicField) u
    have hden : U+alpha ≠ 0 := rational_denominator_ne_zero alpha alpha_cubed u
    let z : CubicField := -(27:CubicField)/16*(U+alpha)^3*y
    have hyz : -(16:CubicField)/27*z/(U+alpha)^3=y := by
      dsimp [z]
      field_simp
    have hcalc : z^2=81*U^6-60*U^3+4 := by
      apply elliptic_to_sextic alpha U z alpha_cubed hden
      rw [hyz]
      exact hy
    have hzq : z^2=(algebraMap ℚ CubicField) (81*u^6-60*u^3+4) := by
      simpa only [U,map_pow,map_add,map_sub,map_mul,map_ofNat] using hcalc
    obtain ⟨v,hv⟩ := square_in_cubicField_of_rational_is_rational z _ hzq
    refine ⟨v,?_⟩
    apply (algebraMap ℚ CubicField).injective
    rw [map_pow,←hv]
    exact hzq

/-- Pure elliptic-Chabauty form: `u` is rational and positive, but the
elliptic `y`-coordinate may be arbitrary in the cubic field. -/
def RestrictedCubicEllipticXPoint : Prop :=
  ∃ A B : ℕ,
    0 < A ∧ 0 < B ∧ ¬ 2 ∣ A ∧ A.Coprime B ∧ ¬ 3 ∣ B ∧
    27*A^3 < 2*B^3 ∧ ∃ y : CubicField,
      y^2=(ellipticX ((A:ℚ)/(B:ℚ)))^3+
        9*(ellipticX ((A:ℚ)/(B:ℚ)))^2+
        32*(ellipticX ((A:ℚ)/(B:ℚ)))+256/9

theorem restricted_elliptic_x_iff_genus_two :
    RestrictedCubicEllipticXPoint ↔
      Erdos672FourCubicGenusTwoExact.RestrictedPositiveGenusTwoPoint := by
  unfold RestrictedCubicEllipticXPoint
    Erdos672FourCubicGenusTwoExact.RestrictedPositiveGenusTwoPoint
  simp only [← rational_sextic_exists_iff_cubic_elliptic_y_exists]

theorem erdos672_four_cubed_iff_no_restricted_elliptic_x :
    Erdos672.Erdos672With 4 3 ↔ ¬ RestrictedCubicEllipticXPoint := by
  rw [Erdos672FourCubicGenusTwoExact.erdos672_four_cubed_iff_no_restricted_genus_two]
  exact not_congr restricted_elliptic_x_iff_genus_two.symm

#print axioms cubicField_finrank
#print axioms square_in_cubicField_of_rational_is_rational
#print axioms rational_sextic_exists_iff_cubic_elliptic_y_exists
#print axioms erdos672_four_cubed_iff_no_restricted_elliptic_x

end Erdos672FourCubicCubicFieldElliptic
