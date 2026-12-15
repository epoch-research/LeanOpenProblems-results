import Submission.Erdos975QuadraticMean

/-!
# Harmonic consequence of the quadratic root mean

A general discrete Abel-summation lemma turns any ordinary mean into the same
logarithmic harmonic mean.  Applied to the root coefficient of `X² + 1`, this
gives the harmonic version needed in small-divisor arguments.
-/

open Polynomial Filter Finset Topology Nat Asymptotics
namespace Erdos975QuadraticArithmetic

open Erdos975SourceAudit

/-- Real harmonic sums are asymptotic to `log N`. -/
lemma reciprocal_sum_div_log_tendsto :
    Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1)) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd := Real.tendsto_harmonic_sub_log.div_atTop hlog
  have hadd : Tendsto (fun N : ℕ ↦
      (((harmonic N : ℚ) : ℝ) - Real.log (N : ℝ)) / Real.log (N : ℝ) + 1)
      atTop (𝓝 1) := by simpa using hd.add_const 1
  apply hadd.congr'
  filter_upwards [hlog.eventually_ne_atTop 0] with N hN
  have hsum : (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1)) =
      ((harmonic N : ℚ) : ℝ) := by
    simp [harmonic, one_div, Rat.cast_sum, Rat.cast_inv, Nat.cast_add]
  rw [hsum]
  field_simp
  ring

/-- The harmonic logarithmic average of a convergent sequence has the same
limit. -/
lemma harmonic_weighted_log_tendsto (u : ℕ → ℝ) (C : ℝ)
    (hu : Tendsto u atTop (𝓝 C)) :
    Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range N, u j / ((j : ℝ) + 1)) / Real.log (N : ℝ))
      atTop (𝓝 C) := by
  let w : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have hw : 0 ≤ w := by intro j; dsimp [w]; positivity
  have hwtop : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, w j) atTop atTop := by
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hsmall : (fun j : ℕ ↦ u j - C) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hu)
  have hsmallw : (fun j : ℕ ↦ (u j - C) * w j) =o[atTop] w := by
    simpa using hsmall.mul_isBigO (isBigO_refl w atTop)
  have hsum := hsmallw.sum_range hw hwtop
  have hwlog : Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range N, w j) / Real.log (N : ℝ)) atTop (𝓝 1) :=
    reciprocal_sum_div_log_tendsto
  have hWbig : (fun N : ℕ ↦ ∑ j ∈ Finset.range N, w j) =O[atTop]
      (fun N : ℕ ↦ Real.log (N : ℝ)) :=
    (isEquivalent_of_tendsto_one hwlog).isBigO
  have herr := (hsum.trans_isBigO hWbig).tendsto_div_nhds_zero
  have hmain := hwlog.const_mul C
  have ht := herr.add hmain
  have ht' : Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range N, (u j - C) * w j) / Real.log (N : ℝ) +
        C * ((∑ j ∈ Finset.range N, w j) / Real.log (N : ℝ)))
      atTop (𝓝 C) := by simpa using ht
  apply ht'.congr
  intro N
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp [w]
  simp only [div_eq_mul_inv]
  ring_nf

/-- Inclusive partial sums, starting at zero. -/
noncomputable def partialCount (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), a i

lemma partialCount_eq_Icc (a : ℕ → ℝ) (ha : a 0 = 0) (N : ℕ) :
    partialCount a N = ∑ i ∈ Finset.Icc 1 N, a i := by
  have hset : Finset.Icc 1 N = (Finset.range (N + 1)).erase 0 := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  rw [hset, Finset.sum_erase _ ha]
  rfl

/-- Finite Abel summation with reciprocal weights. -/
lemma harmonic_abel_identity (a : ℕ → ℝ) (ha : a 0 = 0) (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), a i / (i : ℝ)) =
      partialCount a N / (N : ℝ) +
        ∑ i ∈ Finset.range N, (partialCount a i / (i : ℝ)) / ((i : ℝ) + 1) := by
  have hterm (i : ℕ) : (((i : ℝ) + 1)⁻¹ - (i : ℝ)⁻¹) * partialCount a i =
      -((partialCount a i / (i : ℝ)) / ((i : ℝ) + 1)) := by
    by_cases hi : i = 0
    · subst i
      simp [partialCount, ha]
    · have hiR : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
      have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
  have hb := Finset.sum_range_by_parts (fun i : ℕ ↦ (i : ℝ)⁻¹) a (N + 1)
  simp only [Nat.add_sub_cancel_right, smul_eq_mul, Nat.cast_add, Nat.cast_one] at hb
  change (∑ i ∈ Finset.range (N + 1), (i : ℝ)⁻¹ * a i) =
      (N : ℝ)⁻¹ * partialCount a N -
        ∑ i ∈ Finset.range N, (((i : ℝ) + 1)⁻¹ - (i : ℝ)⁻¹) * partialCount a i at hb
  simp_rw [hterm, Finset.sum_neg_distrib] at hb
  simpa [div_eq_mul_inv, mul_comm] using hb

/-- General Abelian implication from ordinary means to harmonic means. -/
theorem ordinary_mean_implies_harmonic (a : ℕ → ℝ) (ha : a 0 = 0) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.Icc 1 N, a i) / (N : ℝ))
      atTop (𝓝 C)) :
    Tendsto (fun N : ℕ ↦
      (∑ i ∈ Finset.Icc 1 N, a i / (i : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 C) := by
  have hA : Tendsto (fun N : ℕ ↦ partialCount a N / (N : ℝ)) atTop (𝓝 C) := by
    simpa only [partialCount_eq_Icc a ha] using hmean
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := hA.div_atTop hlog
  have hweighted := harmonic_weighted_log_tendsto _ C hA
  have ht := hsmall.add hweighted
  have ht' : Tendsto (fun N : ℕ ↦
      (partialCount a N / (N : ℝ)) / Real.log (N : ℝ) +
        (∑ i ∈ Finset.range N, (partialCount a i / (i : ℝ)) / ((i : ℝ) + 1)) /
          Real.log (N : ℝ)) atTop (𝓝 C) := by simpa using ht
  apply ht'.congr
  intro N
  rw [← add_div, ← harmonic_abel_identity a ha]
  have hset : Finset.Icc 1 N = (Finset.range (N + 1)).erase 0 := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  rw [hset, Finset.sum_erase _ (by simp)]

/-- The roots of `x² + 1 ≡ 0 (mod q)` have the same positive harmonic
constant as their ordinary mean. -/
theorem quadraticRoot_harmonic :
    Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q / (q : ℝ)) /
        Real.log (N : ℝ)) atTop (𝓝 quadraticRootMean) := by
  apply ordinary_mean_implies_harmonic _ _ _ quadraticRoot_mean
  exact ArithmeticFunction.map_zero

/-- The existential harmonic version, with a strictly positive coefficient. -/
theorem exists_positive_quadraticRoot_harmonic :
    ∃ C > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q / (q : ℝ)) /
        Real.log (N : ℝ)) atTop (𝓝 C) :=
  ⟨quadraticRootMean, quadraticRootMean_pos, quadraticRoot_harmonic⟩

/-- Passing from an integer cutoff to a real cutoff preserves the harmonic
root mean. -/
theorem quadraticRoot_harmonic_real :
    Tendsto (fun x : ℝ ↦
      (∑ q ∈ Finset.Icc 1 ⌊x⌋₊, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q / (q : ℝ)) /
        Real.log x) atTop (𝓝 quadraticRootMean) := by
  have hf := quadraticRoot_harmonic.comp (tendsto_nat_floor_atTop (α := ℝ))
  have hequiv : (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ)) ~[atTop] Real.log :=
    (Asymptotics.isEquivalent_nat_floor (R := ℝ)).log tendsto_id
  have hr : Tendsto (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
    exact (isEquivalent_iff_tendsto_one (Real.tendsto_log_atTop.eventually_ne_atTop 0)).mp hequiv
  have h : Tendsto (fun x : ℝ ↦
      ((∑ q ∈ Finset.Icc 1 ⌊x⌋₊,
        polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q / (q : ℝ)) /
          Real.log (⌊x⌋₊ : ℝ)) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x))
      atTop (𝓝 quadraticRootMean) := by simpa using hf.mul hr
  apply h.congr'
  have hfl : Tendsto (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop)
  filter_upwards [hfl.eventually_ne_atTop 0] with x hx
  field_simp

/-- Existential real-cutoff harmonic form with a strictly positive constant. -/
theorem exists_positive_quadraticRoot_harmonic_real :
    ∃ C > (0 : ℝ), Tendsto (fun x : ℝ ↦
      (∑ q ∈ Finset.Icc 1 ⌊x⌋₊, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q / (q : ℝ)) /
        Real.log x) atTop (𝓝 C) :=
  ⟨quadraticRootMean, quadraticRootMean_pos, quadraticRoot_harmonic_real⟩

#print axioms ordinary_mean_implies_harmonic
#print axioms quadraticRoot_harmonic
#print axioms quadraticRoot_harmonic_real
#print axioms exists_positive_quadraticRoot_harmonic_real
#print axioms exists_positive_quadraticRoot_harmonic
end Erdos975QuadraticArithmetic
