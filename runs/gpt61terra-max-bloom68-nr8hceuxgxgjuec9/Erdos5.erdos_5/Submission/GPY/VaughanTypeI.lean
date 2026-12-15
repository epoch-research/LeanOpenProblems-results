import Submission.GPY.CharacterConvolution

/-!
# Vaughan's short Type-I estimates

The two short Type-I pieces are bounded character by character.  For a
nonprincipal primitive character, the proof uses Pólya–Vinogradov; for any
character, including the principal one, it gives a harmonic bound.  These
are finite unconditional estimates and contain no distribution-of-primes
input.
-/

open Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

set_option maxHeartbeats 1500000

namespace GPY.VaughanTypeI

open GPY.HyperbolaIdentity GPY.MonotoneSummation GPY.ScaleBounds
open GPY.VaughanIdentity GPY.VaughanCoefficients GPY.CharacterConvolution
open GPY.PolyaVinogradov

/-- The explicit Pólya–Vinogradov majorant used below. -/
noncomputable def pvBound (q : ℕ) : ℝ :=
  Real.sqrt (q : ℝ) * (1 + 2 * (1 + Real.log (q : ℝ)))

theorem pvBound_nonneg (q : ℕ) : 0 ≤ pvBound q := by
  have h := Real.log_natCast_nonneg q
  unfold pvBound
  positivity

/-- The logarithm of a natural number up to `T` is bounded by the common
logarithmic scale. -/
theorem log_nat_le_logScale {n T : ℕ} (hnT : n ≤ T) :
    Real.log (n : ℝ) ≤ logScale T := by
  have h := logScale_mono hnT
  dsimp [logScale] at h ⊢
  linarith

/-- Trivial bound for a logarithmically weighted character prefix. -/
theorem log_characterSum_le_length (q n T : ℕ) (hnT : n ≤ T)
    (χ : DirichletCharacter ℂ q) :
    ‖characterSum q n ArithmeticFunction.log χ‖ ≤ (n : ℝ) * logScale T := by
  apply characterSum_le_length q n ArithmeticFunction.log χ (logScale T)
    (le_trans (by norm_num) (logScale_ge_one T))
  intro m hm
  rw [ArithmeticFunction.log_apply, abs_of_nonneg (Real.log_natCast_nonneg m)]
  exact log_nat_le_logScale ((Finset.mem_Icc.mp hm).2.trans hnT)

/-- A primitive nonprincipal character has square-root cancellation even
with the logarithmic weight. -/
theorem primitive_log_characterSum_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1 < q)
    (n T : ℕ) (hnT : n ≤ T) :
    ‖characterSum q n ArithmeticFunction.log χ‖ ≤ 2 * logScale T * pvBound q := by
  have hp := primitive_log_prefix_le χ hχ hq n
  have hfirst : ‖characterSum q n ArithmeticFunction.log χ‖ ≤
      2 * logScale n * pvBound q := by
    unfold characterSum
    rw [sum_Icc_one_eq_range]
    simpa only [ArithmeticFunction.log_apply, Nat.add_comm, pvBound] using hp
  exact hfirst.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (logScale_mono hnT) (by norm_num)) (pvBound_nonneg q))

/-- Trivial and Pólya–Vinogradov estimates for the unweighted prefix. -/
theorem zeta_characterSum_le_length (q n : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖characterSum q n (ζ : ArithmeticFunction ℝ) χ‖ ≤ (n : ℝ) := by
  have h := characterSum_le_length q n (ζ : ArithmeticFunction ℝ) χ 1 (by norm_num) (by
    intro m hm
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    simp [ArithmeticFunction.zeta_apply, hm0])
  simpa using h

theorem primitive_zeta_characterSum_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1 < q) (n : ℕ) :
    ‖characterSum q n (ζ : ArithmeticFunction ℝ) χ‖ ≤ pvBound q := by
  unfold characterSum
  rw [sum_Icc_one_eq_range]
  have heq : (∑ i ∈ Finset.range n,
      (((ζ : ArithmeticFunction ℝ) (1 + i) : ℝ) : ℂ) * χ ((1 + i : ℕ) : ZMod q)) =
      ∑ i ∈ Finset.range n, χ ((1 + i : ℕ) : ZMod q) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [ArithmeticFunction.zeta_apply]
  rw [heq]
  exact primitive_character_interval_le χ hχ hq n 1

/-- The short part of the third Vaughan coefficient. -/
noncomputable def shortTypeI (U V : ℕ) : ArithmeticFunction ℝ :=
  cutoff U (shortCoefficient U V) * (ζ : ArithmeticFunction ℝ)

/-- The complementary coefficient for the dyadic Type-I/II treatment. -/
noncomputable def longTypeICoefficient (U V : ℕ) : ArithmeticFunction ℝ :=
  shortCoefficient U V - cutoff U (shortCoefficient U V)

noncomputable def longTypeI (U V : ℕ) : ArithmeticFunction ℝ :=
  longTypeICoefficient U V * (ζ : ArithmeticFunction ℝ)

/-- Exact decomposition of Vaughan's third term into short and long
convolution pieces. -/
theorem term3_eq_short_add_long (U V : ℕ) :
    term3 U V = -(shortTypeI U V + longTypeI U V) := by
  rw [term3_eq_shortCoefficient_mul_zeta]
  unfold shortTypeI longTypeI longTypeICoefficient
  congr 1
  ring

/-- The long coefficient is supported strictly above `U`. -/
theorem longTypeICoefficient_apply (U V n : ℕ) :
    longTypeICoefficient U V n = if U < n then shortCoefficient U V n else 0 := by
  rw [longTypeICoefficient, sub_apply, cutoff_apply]
  by_cases hn : n ≤ U
  · simp [hn, not_lt_of_ge hn]
  · simp [hn, Nat.lt_of_not_ge hn]

/-- It is also supported at most `U*V` and is bounded by `log n`. -/
theorem longTypeICoefficient_eq_zero_of_mul_lt (U V n : ℕ) (hn : U * V < n) :
    longTypeICoefficient U V n = 0 := by
  rw [longTypeICoefficient_apply]
  split_ifs
  · exact shortCoefficient_eq_zero_of_mul_lt U V n hn
  · rfl

theorem abs_longTypeICoefficient_le_log (U V n : ℕ) :
    |longTypeICoefficient U V n| ≤ Real.log (n : ℝ) := by
  rw [longTypeICoefficient_apply]
  split_ifs
  · exact abs_shortCoefficient_le_log U V n
  · simpa using Real.log_natCast_nonneg n

/-- The second Vaughan piece, for any character, has the harmonic bound
`T (1+log T)^2`.  This handles the unique primitive character mod 1. -/
theorem term2_trivial (q T V y : ℕ) (hyT : y ≤ T) (χ : DirichletCharacter ℂ q) :
    ‖characterSum q y (term2 V) χ‖ ≤ (T : ℝ) * logScale T ^ 2 := by
  have hL : 0 ≤ logScale T := (logScale_ge_one T).trans' (by norm_num)
  have hLy : 0 ≤ logScale y := (logScale_ge_one y).trans' (by norm_num)
  have h := convolution_le_harmonic q y (cutoff V (μ : ArithmeticFunction ℝ))
    ArithmeticFunction.log χ 1 (logScale T) (by norm_num) hL
    (fun d hd => abs_cutoff_moebius_le_one V d)
    (fun n hn => log_characterSum_le_length q n T (hn.trans hyT) χ)
  change ‖characterSum q y (term2 V) χ‖ ≤ _ at h
  have hprod : (y : ℝ) * logScale y ≤ (T : ℝ) * logScale T :=
    mul_le_mul (by exact_mod_cast hyT) (logScale_mono hyT) hLy (Nat.cast_nonneg T)
  calc
    _ ≤ 1 * logScale T * (y : ℝ) * logScale y := h
    _ = logScale T * ((y : ℝ) * logScale y) := by ring
    _ ≤ logScale T * ((T : ℝ) * logScale T) := mul_le_mul_of_nonneg_left hprod hL
    _ = _ := by ring

/-- For a primitive modulus greater than one, Pólya–Vinogradov controls the
second Vaughan piece by `2 V (1+log T) pvBound(q)`. -/
theorem term2_primitive (q T V y : ℕ) [NeZero q] (hyT : y ≤ T)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1 < q) :
    ‖characterSum q y (term2 V) χ‖ ≤
      (V : ℝ) * (2 * logScale T * pvBound q) := by
  have hB : 0 ≤ 2 * logScale T * pvBound q := by
    have := logScale_ge_one T
    exact mul_nonneg (by positivity) (pvBound_nonneg q)
  have h := convolution_le_short q y V (cutoff V (μ : ArithmeticFunction ℝ))
    ArithmeticFunction.log χ 1 (2 * logScale T * pvBound q) (by norm_num) hB
    (by intro d hd; simp [cutoff_apply, Nat.not_le_of_gt hd])
    (fun d hd => abs_cutoff_moebius_le_one V d)
    (fun n hn => primitive_log_characterSum_le χ hχ hq n T (hn.trans hyT))
  simpa only [term2, mul_one] using h

/-- The short part of Vaughan's third piece has the same harmonic bound. -/
theorem shortTypeI_trivial (q T U V y : ℕ) (hyT : y ≤ T)
    (χ : DirichletCharacter ℂ q) :
    ‖characterSum q y (shortTypeI U V) χ‖ ≤ (T : ℝ) * logScale T ^ 2 := by
  have hL : 0 ≤ logScale T := (logScale_ge_one T).trans' (by norm_num)
  have hLy : 0 ≤ logScale y := (logScale_ge_one y).trans' (by norm_num)
  have hf (d : ℕ) (hd : d ∈ Finset.Icc 1 y) :
      |cutoff U (shortCoefficient U V) d| ≤ logScale T := by
    rw [cutoff_apply]
    by_cases hdu : d ≤ U
    · rw [if_pos hdu]
      exact (abs_shortCoefficient_le_log U V d).trans
        (log_nat_le_logScale ((Finset.mem_Icc.mp hd).2.trans hyT))
    · simp [hdu, hL]
  have h := convolution_le_harmonic q y (cutoff U (shortCoefficient U V))
    (ζ : ArithmeticFunction ℝ) χ (logScale T) 1 hL (by norm_num) hf
    (fun n hn => by simpa using zeta_characterSum_le_length q n χ)
  change ‖characterSum q y (shortTypeI U V) χ‖ ≤ _ at h
  have hprod : (y : ℝ) * logScale y ≤ (T : ℝ) * logScale T :=
    mul_le_mul (by exact_mod_cast hyT) (logScale_mono hyT) hLy (Nat.cast_nonneg T)
  calc
    _ ≤ logScale T * 1 * (y : ℝ) * logScale y := h
    _ = logScale T * ((y : ℝ) * logScale y) := by ring
    _ ≤ logScale T * ((T : ℝ) * logScale T) := mul_le_mul_of_nonneg_left hprod hL
    _ = _ := by ring

/-- For a primitive modulus greater than one, the short third piece is
bounded by `U (1+log T) pvBound(q)`. -/
theorem shortTypeI_primitive (q T U V y : ℕ) [NeZero q] (hyT : y ≤ T)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1 < q) :
    ‖characterSum q y (shortTypeI U V) χ‖ ≤
      (U : ℝ) * logScale T * pvBound q := by
  have hL : 0 ≤ logScale T := (logScale_ge_one T).trans' (by norm_num)
  have hf (d : ℕ) (hd : d ∈ Finset.Icc 1 y) :
      |cutoff U (shortCoefficient U V) d| ≤ logScale T := by
    rw [cutoff_apply]
    by_cases hdu : d ≤ U
    · rw [if_pos hdu]
      exact (abs_shortCoefficient_le_log U V d).trans
        (log_nat_le_logScale ((Finset.mem_Icc.mp hd).2.trans hyT))
    · simp [hdu, hL]
  have h := convolution_le_short q y U (cutoff U (shortCoefficient U V))
    (ζ : ArithmeticFunction ℝ) χ (logScale T) (pvBound q) hL (pvBound_nonneg q)
    (by intro d hd; simp [cutoff_apply, Nat.not_le_of_gt hd]) hf
    (fun n hn => primitive_zeta_characterSum_le χ hχ hq n)
  exact h

#print axioms log_characterSum_le_length
#print axioms primitive_log_characterSum_le
#print axioms primitive_zeta_characterSum_le
#print axioms term3_eq_short_add_long
#print axioms abs_longTypeICoefficient_le_log
#print axioms term2_trivial
#print axioms term2_primitive
#print axioms shortTypeI_trivial
#print axioms shortTypeI_primitive

end GPY.VaughanTypeI
