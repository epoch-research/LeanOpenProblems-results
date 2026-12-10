import Mathlib

/-! Differential-field identities for the no-ES static one-curve argument (f-181).
No submission code is imported. -/

namespace Erdos104.CurveSeparation

variable {k F : Type*} [CommRing k] [Field F] [Algebra k F]

private lemma logDeriv_div (X : Derivation k F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    X (a / b) / (a / b) = X a / a - X b / b := by
  simp only [Derivation.leibniz_div, smul_eq_mul]
  field_simp

/-- The log cross-derivative test for algebraic local additivity, without logarithms. -/
theorem curvature_identity (X Y : Derivation k F F) (hcomm : ∀ a, Y (X a) = X (Y a))
    (z : F) (hx : X z ≠ 0) (hy : Y z ≠ 0) :
    let R := X z / Y z
    let J := X (Y z) / (X z * Y z)
    Y (X R / R) = Y z * X J - X z * Y J := by
  dsimp only
  rw [logDeriv_div X hx hy]
  simp only [map_sub, Derivation.leibniz_div, Derivation.leibniz, smul_eq_mul, hcomm]
  field_simp
  ring

/-- Once alpha, beta depend only on the two slots, their common factor H is
constant in the derivation tangent to z. -/
theorem last_slot (X Y : Derivation k F F) {z H a b : F} (hcomm : Y (X z) = X (Y z))
    (ha : H * X z = a) (hb : H * Y z = b) (hya : Y a = 0) (hxb : X b = 0) :
    Y z * X H - X z * Y H = 0 := by
  have h1 := congrArg (fun t => Y t) ha
  have h2 := congrArg (fun t => X t) hb
  simp only [Derivation.leibniz, smul_eq_mul, hcomm, hya, hxb] at h1 h2
  linear_combination h2 - h1

open Polynomial Differential

private lemma coeff_euler {A : Type*} [CommRing A] (p : A[X]) (j : ℕ) :
    (X * derivative p).coeff j = (j : A) * p.coeff j := by
  cases j with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- If r has logarithmic derivative b from its coefficient field, each coefficient
of the monic minimal polynomial is an eigenvector. This can be used for the
constant of an algebraic differential-field extension as well (b=0). -/
theorem minpoly_eigen_coeff {A L : Type*} [Field A] [Field L] [Algebra A L]
    [Differential A] [Differential L] [DifferentialAlgebra A L]
    (r : L) (b : A) (hr : IsIntegral A r) (hbr : r′ = algebraMap A L b * r) (j : ℕ) :
    let p := minpoly A r
    (p.coeff j)′ = ((p.natDegree : A) - (j : A)) * b * p.coeff j := by
  let p := minpoly A r
  let q : A[X] := mapCoeffs p + C b * (X * derivative p) - C ((p.natDegree : A)*b) * p
  have hp : aeval r p = 0 := minpoly.aeval A r
  have hq : aeval r q = 0 := by
    have ht := deriv_aeval_eq r p
    simp only [hp, map_zero, hbr] at ht
    simp only [q, map_sub, map_add, map_mul, aeval_C, aeval_X, hp, mul_zero, sub_zero]
    linear_combination -ht
  have hc (i : ℕ) : q.coeff i = (p.coeff i)′ + b*((i : A)*p.coeff i) -
      ((p.natDegree : A)*b)*p.coeff i := by
    simp only [q, coeff_sub, coeff_add, coeff_mapCoeffs, coeff_C_mul, coeff_euler]
  have hzero : q = 0 := by
    by_contra hh
    have hle := natDegree_le_of_dvd (minpoly.dvd A r hq) hh
    change p.natDegree ≤ q.natDegree at hle
    have ht : q.coeff q.natDegree = 0 := by
      rcases eq_or_lt_of_le hle with hd|hd
      · rw [← hd, hc, (minpoly.monic hr).coeff_natDegree]
        simp; ring
      · rw [hc, coeff_eq_zero_of_natDegree_lt hd]; simp
    rw [coeff_natDegree] at ht
    exact (leadingCoeff_ne_zero.mpr hh) ht
  have hz := hc j
  rw [hzero, coeff_zero] at hz
  change (p.coeff j)′ = ((p.natDegree : A) - (j : A)) * b * p.coeff j
  linear_combination -hz

/-- Constant term descent: a nonzero algebraic eigenfunction supplies a
nonzero eigenfunction in the base for the eigenvalue scaled by its algebraic degree. -/
theorem exists_base_eigen {A L : Type*} [Field A] [Field L] [Algebra A L]
    [Differential A] [Differential L] [DifferentialAlgebra A L]
    {r : L} {b : A} (hr : IsIntegral A r) (hr0 : r ≠ 0)
    (he : r′ = algebraMap A L b * r) :
    ∃ v : A, v ≠ 0 ∧ v′ = ((minpoly A r).natDegree : A) * b * v := by
  refine ⟨(minpoly A r).coeff 0, minpoly.coeff_zero_ne_zero hr hr0, ?_⟩
  simpa using minpoly_eigen_coeff r b hr he 0

/-- The minimal polynomial of any algebraic constant has only constant coefficients. -/
theorem const_minpoly_coeff {A L : Type*} [Field A] [Field L] [Algebra A L]
    [Differential A] [Differential L] [DifferentialAlgebra A L]
    {r : L} (hr : IsIntegral A r) (he : r′ = 0) (j : ℕ) :
    ((minpoly A r).coeff j)′ = 0 := by
  simpa using minpoly_eigen_coeff r (0 : A) hr (by simpa using he) j

private theorem natDegree_mapCoeffs_le {A : Type*} [Field A] [Differential A] (p : A[X]) :
    (mapCoeffs p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    simp [coeff_eq_zero_of_natDegree_lt hn]

/-- Leading coefficients specialize a rational eigenfunction at infinity, without
assuming that any designated point is outside its polar locus. -/
theorem polynomial_pair_eigen {A : Type*} [Field A] [Differential A]
    {P Q : A[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) {b : A}
    (h : mapCoeffs P * Q - P * mapCoeffs Q = C b * (P * Q)) :
    ∃ v : A, v ≠ 0 ∧ v′ = b * v := by
  have he := congrArg (fun p : A[X] => p.coeff (P.natDegree + Q.natDegree)) h
  simp only [coeff_sub, coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le (natDegree_mapCoeffs_le P) (le_refl Q.natDegree),
    coeff_mul_add_eq_of_natDegree_le (le_refl P.natDegree) (natDegree_mapCoeffs_le Q),
    coeff_mul_add_eq_of_natDegree_le (le_refl P.natDegree) (le_refl Q.natDegree),
    coeff_mapCoeffs, coeff_natDegree] at he
  have hq : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  refine ⟨P.leadingCoeff / Q.leadingCoeff, div_ne_zero (leadingCoeff_ne_zero.mpr hP) hq, ?_⟩
  simp only [Derivation.leibniz_div, smul_eq_mul]
  field_simp
  linear_combination he

/-- Adjoining a transcendental constant does not produce a new eigenvalue
for the equation D r = b r with nonzero r and b in the old field. -/
theorem eigen_descends_rational {A L : Type*} [Field A] [Field L] [Algebra A L]
    [Differential A] [Differential L] [DifferentialAlgebra A L] {t r : L}
    {b : A} (ht : Transcendental A t) (hdt : t′ = 0)
    (hr : r ∈ IntermediateField.adjoin A {t}) (hr0 : r ≠ 0)
    (he : r′ = algebraMap A L b * r) : ∃ v : A, v ≠ 0 ∧ v′ = b * v := by
  obtain ⟨P, Q, hrpq⟩ := (IntermediateField.mem_adjoin_simple_iff A r).mp hr
  have hP : P ≠ 0 := fun e => hr0 (by simp [hrpq, e])
  have hQ : Q ≠ 0 := fun e => hr0 (by simp [hrpq, e])
  have hq : aeval t Q ≠ 0 := fun e => hQ (transcendental_iff.mp ht Q e)
  have hval (g : A[X]) : (aeval t g)′ = aeval t (mapCoeffs g) := by
    rw [deriv_aeval_eq, hdt, mul_zero, add_zero]
  apply polynomial_pair_eigen hP hQ
  apply transcendental_iff_injective.mp ht
  simp only [map_sub, map_mul, aeval_C]
  rw [hrpq, Derivation.leibniz_div, hval, hval] at he
  simp only [smul_eq_mul] at he
  field_simp [hq] at he
  linear_combination he

/-- Combining the minimal-polynomial and leading-coefficient descents.
First adjoin one transcendental constant, then any algebraic eigenfunction. -/
theorem scaled_eigen_descends {A M L : Type*} [Field A] [Field M] [Field L]
    [Algebra A M] [Algebra M L] [Differential A] [Differential M] [Differential L]
    [DifferentialAlgebra A M] [DifferentialAlgebra M L] {t : M} {r : L} {b : A}
    (ht : Transcendental A t) (hdt : t′ = 0) (hgen : IntermediateField.adjoin A {t} = ⊤)
    (hr : IsIntegral M r) (hr0 : r ≠ 0)
    (he : r′ = algebraMap M L (algebraMap A M b) * r) :
    ∃ v : A, v ≠ 0 ∧ v′ = ((minpoly M r).natDegree : A) * b * v := by
  obtain ⟨v, hv, heig⟩ := exists_base_eigen hr hr0 he
  apply eigen_descends_rational ht hdt (r := v) (by rw [hgen]; trivial) hv
  simpa using heig

/-- Undo the integer factor in the eigenvalue, then separate the ratio.
Takes place in one ambient algebraically closed field. -/
theorem split_ratio_of_scaled_eigen [CharZero F] [IsAlgClosed F] (X Y : Derivation k F F)
    {r v : F} {n : ℕ} (hr : r ≠ 0) (hv : v ≠ 0) (hn : 0 < n) (hy : Y v = 0)
    (hx : X v = (n : F) * (X r / r) * v) :
    ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ Y a = 0 ∧ X b = 0 ∧ r = a / b := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq v hn
    have ha0 : a ≠ 0 := fun e => hv (ha.symm.trans (by simp [e]))
    have hp : ((n.succ : ℕ) : F) * a^n ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr n.succ_ne_zero) (pow_ne_zero _ ha0)
    have hxa : X a = X r / r * a := by
      have hh := congrArg (fun s => X s) ha
      rw [Derivation.leibniz_pow, hx, ← ha, pow_succ] at hh
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul] at hh
      apply mul_left_cancel₀ hp
      linear_combination hh
    have hya : Y a = 0 := by
      have hh := congrArg (fun s => Y s) ha
      rw [Derivation.leibniz_pow, hy] at hh
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul] at hh
      apply mul_left_cancel₀ hp
      linear_combination hh
    refine ⟨a, a/r, ha0, div_ne_zero ha0 hr, hya, ?_, ?_⟩
    · simp only [Derivation.leibniz_div, smul_eq_mul, hxa]
      field_simp
      ring
    · field_simp

end Erdos104.CurveSeparation
