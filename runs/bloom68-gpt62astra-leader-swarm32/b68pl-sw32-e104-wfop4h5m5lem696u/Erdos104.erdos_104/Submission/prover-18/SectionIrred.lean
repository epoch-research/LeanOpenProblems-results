import Submission.SectionDegree

/-! # Irreducible quartic sections of the lifted surface

The nonvertical chart is primitive quadratic in `Y` with discriminant of **odd**
degree three in `X`. In the other nondegenerate chart the discriminant has a
simple zero at `X = 0`. Both statements apply without any reality assumption on
coefficient values, in particular over any field extension of the complex numbers.
-/
noncomputable section
open Polynomial
namespace Erdos104.SectionDegree
variable {K : Type*} [Field K]

private abbrev iota (K : Type*) [Field K] := algebraMap K[X] (RatFunc K)

/-- A polynomial square in the fraction field is a square in `K[X]`. -/
private lemma reflects_sq {f : K[X]} {x : RatFunc K} (hx:x^2=iota K f) : ∃q:K[X],q^2=f := by
  obtain ⟨q,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R:=K[X])
    (x:=x) (n:=2) (by decide) (hx ▸ isIntegral_algebraMap)
  exact ⟨q,RatFunc.algebraMap_injective K (by simpa only [map_pow] using hx)⟩

private lemma no_sq_odd {f : K[X]} (hf:Odd f.natDegree) (x:RatFunc K) : x^2 ≠ iota K f := by
  rintro hx
  obtain ⟨q,rfl⟩ := reflects_sq hx
  rw [natDegree_pow] at hf
  obtain ⟨v,hv⟩ := hf
  omega

private lemma no_sq_simple {f : K[X]} (a:K) (hf:f.eval a=0) (hf':f.derivative.eval a≠0) (x:RatFunc K) : x^2 ≠ iota K f := by
  rintro hx
  obtain ⟨q,rfl⟩ := reflects_sq hx
  simp only [eval_pow, sq_eq_zero_iff] at hf
  exact hf' (by simp [derivative_pow,hf])

private def quad {L : Type*} [CommRing L] (A B E : L) : L[X] := C A*X^2+C B*X+C E

/-- A quadratic given by polynomial coefficients is irreducible over the
fraction field when its discriminant is nonsquare there. -/
private lemma quad_ir (A B E : K[X]) (ha:A≠0) (hd : ∀ x : RatFunc K, x^2 ≠ iota K (B^2-4*A*E)) :
    Irreducible ((quad A B E).map (iota K)) := by
  simp only [quad,Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X]
  have hl : iota K A≠0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr ha
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_quadratic hl]; decide
  · intro z h
    simp only [IsRoot.def,eval_add,eval_mul,eval_C,eval_pow,eval_X] at h
    apply hd (2*iota K A*z+iota K B)
    simp only [map_sub,map_pow,map_mul,map_ofNat]
    linear_combination 4*iota K A*h

private def sa (r u:K) : K[X] := C r*X+C u
private def sb (s d:K) : K[X] := C s*X+C d
private def sc (r:K) : K[X] := 4*C (r^2)*X

private lemma slope_quad (r s u d:K) : slope r s u d = quad ((sa r u)^2) (2*sa r u*sb s d-sc r) ((sb s d)^2) := by
  unfold slope quad sa sb sc
  simp only [C_pow,C_mul,C_add,C_sub,C_ofNat]
  ring

private lemma sa_ne (r u:K) (hu:u≠0) : sa r u ≠ 0 := by
  intro h; apply hu
  simpa only [sa,eval_add,eval_mul,eval_C,eval_X,mul_zero,zero_add,eval_zero] using congrArg (eval 0) h

private lemma slope_disc (r s u d:K) :
    (2*sa r u*sb s d-sc r)^2 - 4*(sa r u)^2*(sb s d)^2 =
       C (16*r^2)*X*(C (r^2)*X - (C r*X+C u)*(C s*X+C d)) := by
  unfold sa sb sc; simp only [C_pow,C_mul,C_ofNat]; ring

/-- Irreducibility of the actual equation in the generic vertical fiber. -/
theorem slope_irreducible_rat [CharZero K] (r s u d:K) (hr:r≠0) (hs:s≠0) (hu:u≠0) : Irreducible ((slope r s u d).map (algebraMap K[X] (RatFunc K))) := by
  rw [slope_quad]
  apply quad_ir _ _ _ (pow_ne_zero _ (sa_ne r u hu))
  rw [slope_disc]
  have h : (C (16*r^2)*X*(C (r^2)*X-(C r*X+C u)*(C s*X+C d))).natDegree=3 := by
    compute_degree <;> first | positivity | grind
  exact no_sq_odd (h ▸ (by decide : Odd 3))

private lemma quad_coeffs {L : Type*} [CommRing L] (A B E : L) :
    (quad A B E).coeff 2 = A ∧ (quad A B E).coeff 1 = B ∧ (quad A B E).coeff 0 = E := by
  simp [quad,coeff_X_pow,coeff_X]

theorem slope_primitive [CharZero K] (r s u d:K) (hr:r≠0) (hu:u≠0) : (slope r s u d).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]; intro g hg
  rw [slope_quad] at hg
  have hco := (C_dvd_iff_dvd_coeff ..).mp hg
  have h2 := hco 2; have h1 := hco 1
  rw [(quad_coeffs ..).1] at h2; rw [(quad_coeffs ..).2.1] at h1
  by_contra h
  obtain ⟨p,hir,hp⟩ := WfDvdMonoid.exists_irreducible_factor h (ne_zero_of_dvd_ne_zero (pow_ne_zero _ (sa_ne _ _ hu)) h2)
  have hpa : p ∣ sa r u := (hir.prime.dvd_pow_iff_dvd (by decide)).mp (hp.trans h2)
  have H : p ∣ sc r := by
    have hx : p ∣ 2*sa r u*sb s d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpa 2) _
    convert dvd_sub hx (hp.trans h1) using 1; ring
  have hx : p ∣ (X:K[X]) := by
    have H0 : IsUnit (C (4*r^2)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hr)))
    apply H0.dvd_mul_left.mp
    simpa only [sc,C_mul,C_ofNat] using H
  apply hir.not_isUnit (isUnit_of_dvd_unit (y:=C u) ?_ (isUnit_C.mpr hu.isUnit))
  have h' := dvd_sub hpa (dvd_mul_of_dvd_right hx (C r))
  simpa [sa] using h'

/-- The nonvertical, nonhorizontal plane section is irreducible in the full
bivariate polynomial ring, even if the *unlifted* quartic factors. -/
theorem slope_irreducible [CharZero K] (r s u d:K) (hr:r≠0) (hs:s≠0) (hu:u≠0) : Irreducible (slope r s u d) :=
  (slope_primitive r s u d hr hu).irreducible_iff_irreducible_map_fraction_map.mpr (slope_irreducible_rat r s u d hr hs hu)

private def vb (s d:K) : K[X] := C s*X^2+C d*X
private def vc (s u d:K) : K[X] := 4*C u*X*(C s*X+C d)
private lemma vertical_quad (s u d:K) : vertical s u d = quad (C u^2) (2*C u*vb s d) ((vb s d)^2 + vc s u d) := by
  unfold vertical quad vb vc
  simp only [C_pow,C_mul,C_add,C_ofNat]; ring
private lemma vertical_disc (s u d:K) : (2*C u*vb s d)^2 - 4* (C u)^2 *((vb s d)^2+vc s u d) = C (-16*u^3)*X*(C s*X+C d) := by
  unfold vb vc; simp only [C_pow,C_mul,C_neg,C_ofNat]; ring

theorem vertical_irreducible_rat [CharZero K] (s u d:K) (hu:u≠0) (hd:d≠0) : Irreducible ((vertical s u d).map (algebraMap K[X] (RatFunc K))) := by
  rw [vertical_quad]
  apply quad_ir _ _ _ (pow_ne_zero _ (C_ne_zero.mpr hu))
  rw [vertical_disc]
  apply no_sq_simple 0 <;> simp [derivative_mul,hu,hd]

theorem vertical_primitive (s u d:K) (hu:u≠0) : (vertical s u d).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]; intro g hg
  rw [vertical_quad] at hg
  have h2 := (C_dvd_iff_dvd_coeff ..).mp hg 2
  rw [(quad_coeffs ..).1] at h2
  exact isUnit_of_dvd_unit h2 ((isUnit_C.mpr hu.isUnit).pow _)

/-- If the vertical plane avoids the origin, its chart is irreducible. -/
theorem vertical_irreducible [CharZero K] (s u d:K) (hu:u≠0) (hd:d≠0) : Irreducible (vertical s u d) :=
  (vertical_primitive s u d hu).irreducible_iff_irreducible_map_fraction_map.mpr (vertical_irreducible_rat s u d hu hd)

/-- Column total-degree bounds and a nonzero homogeneous term, in the form used by
`GenericSecant.Bounded` at total degree four (oblique chart). -/
theorem slope_bounds (r s u d:K) (hr:r≠0) (hu:u≠0) :
    (slope r s u d).natDegree = 2 ∧
    (∀ j:ℕ,j≤4 → ((slope r s u d).coeff j).natDegree ≤ 4-j) ∧
    ((slope r s u d).coeff 2).coeff 2 ≠ 0 := by
  rw [slope_quad]
  let A := sa r u ^ 2
  let B := 2 * sa r u * sb s d - sc r
  let E := sb s d ^ 2
  have hc := quad_coeffs A B E
  have hn : (quad A B E).natDegree=2 := natDegree_quadratic (pow_ne_zero _ (sa_ne _ _ hu))
  change (quad A B E).natDegree=2 ∧ _
  refine ⟨hn,?_,?_⟩
  · intro j hj
    change ((quad A B E).coeff j).natDegree ≤ 4-j
    interval_cases j
    · rw [hc.2.2]; dsimp [E,sb]; compute_degree; decide
    · rw [hc.2.1]; dsimp [B,sa,sb,sc]; compute_degree; decide
    · rw [hc.1]; dsimp [A,sa]; compute_degree
    all_goals rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  · change ((quad A B E).coeff 2).coeff 2 ≠ 0
    rw [hc.1]
    have h : A.natDegree = 2 := by dsimp [A,sa]; compute_degree!
    rw [← h,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (pow_ne_zero _ (sa_ne r u hu))

/-- Column total-degree bounds and nonzero pure fourth power (vertical chart). -/
theorem vertical_bounds (s u d:K) (hs:s≠0) (hu:u≠0) :
    (vertical s u d).natDegree=2 ∧
    (∀ j:ℕ,j≤4 → ((vertical s u d).coeff j).natDegree ≤ 4-j) ∧
    ((vertical s u d).coeff 0).coeff 4≠0 := by
  rw [vertical_quad]
  let A := (C u)^2
  let B := 2*C u*vb s d
  let E := (vb s d)^2 + vc s u d
  have hc := quad_coeffs A B E
  have hn : (quad A B E).natDegree=2 := natDegree_quadratic (pow_ne_zero _ (C_ne_zero.mpr hu))
  change (quad A B E).natDegree=2 ∧ _
  refine ⟨hn,?_,?_⟩
  · intro j hj
    change ((quad A B E).coeff j).natDegree ≤ 4-j
    interval_cases j
    · rw [hc.2.2]; dsimp [E,vb,vc]; compute_degree
    · rw [hc.2.1]; dsimp [B,vb]; compute_degree; decide
    · rw [hc.1]; dsimp [A]; compute_degree; decide
    all_goals rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  · change ((quad A B E).coeff 0).coeff 4≠0
    rw [hc.2.2]
    have h : E.natDegree=4 := by dsimp [E,vb,vc]; compute_degree!
    have hz:E≠0 := fun e => by simp [e] at h
    rw [← h,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hz

end Erdos104.SectionDegree
