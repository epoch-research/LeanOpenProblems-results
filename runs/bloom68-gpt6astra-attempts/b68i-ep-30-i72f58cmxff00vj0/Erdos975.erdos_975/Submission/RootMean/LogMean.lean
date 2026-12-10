import Submission.RootMean.MeanTransfer

/-!
Partial summation transfers any linear coefficient mean to a logarithmic weighted
mean. No Tauberian theorem, power-saving error term, or nonnegativity is needed.
-/

open Filter Finset Asymptotics
open scoped Topology

namespace RootMean975

noncomputable def harmonicWeight (a : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => a n / (n : ℝ), by simp⟩

@[simp] lemma harmonicWeight_apply (a : ArithmeticFunction ℝ) (n : ℕ) :
    harmonicWeight a n = a n / (n : ℝ) := rfl

/-- An exact finite partial-summation identity, including the cutoff zero. -/
lemma harmonic_partialSum_identity (a : ArithmeticFunction ℝ) (N : ℕ) :
    partialSum (harmonicWeight a) N = partialSum a N / N +
      ∑ j ∈ range N, (partialSum a j / (j : ℝ)) * (1 / ((j : ℝ) + 1)) := by
  have hstep (b : ArithmeticFunction ℝ) (n : ℕ) :
      partialSum b (n + 1 : ℕ) = partialSum b n + b (n + 1) := by
    simp only [partialSum_nat]
    exact sum_Ioc_succ_top (Nat.zero_le n) _
  induction N with
  | zero => simp
  | succ N ih =>
    rw [hstep, hstep, harmonicWeight_apply, ih, sum_range_succ]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp
      ring

lemma harmonic_sum_div_log :
    Tendsto (fun N : ℕ => (∑ j ∈ range N, 1 / ((j : ℝ) + 1)) / Real.log N)
      atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := Real.tendsto_harmonic_sub_log.div_atTop hlog
  have heq : (fun N : ℕ => ((harmonic N : ℝ) - Real.log N) / Real.log N) =ᶠ[atTop]
      (fun N => (∑ j ∈ range N, 1 / ((j : ℝ) + 1)) / Real.log N - 1) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN' : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    rw [sub_div, div_self (ne_of_gt (Real.log_pos hN'))]
    congr 2
    simp [harmonic, Rat.cast_sum, one_div]
  exact (tendsto_sub_nhds_zero_iff.mp (ht.congr' heq))

/-- The weighted mean of a sequence whose unweighted mean tends to `L`. -/
theorem logarithmic_mean_nat (a : ArithmeticFunction ℝ) {L : ℝ}
    (ha : Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, a n) / N) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => partialSum (harmonicWeight a) N / Real.log N)
      atTop (𝓝 L) := by
  let u : ℕ → ℝ := fun N => partialSum a N / N
  let w : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 L) := by simpa [u] using ha
  have hw : 0 ≤ w := fun N => by dsimp [w]; positivity
  have hwtop : Tendsto (fun N => ∑ j ∈ range N, w j) atTop atTop := by
    simpa only [w] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hsmall : (fun N => (u N - L) * w N) =o[atTop] w := by
    simpa only [one_mul] using
      ((isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hu)).mul_isBigO
        (isBigO_refl w atTop)
  have herr := (hsmall.sum_range hw hwtop).tendsto_div_nhds_zero
  have hW : Tendsto (fun N => (∑ j ∈ range N, w j) / Real.log N) atTop (𝓝 1) :=
    harmonic_sum_div_log
  have herrlog : Tendsto
      (fun N => (∑ j ∈ range N, (u j - L) * w j) / Real.log N) atTop (𝓝 0) := by
    have ht := herr.mul hW
    simp only [zero_mul] at ht
    apply ht.congr'
    filter_upwards [hwtop.eventually_ne_atTop 0] with N hN
    field_simp
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmain := (hu.div_atTop hlog).add (herrlog.add (hW.const_mul L))
  simp only [mul_one, zero_add] at hmain
  apply hmain.congr
  intro N
  rw [harmonic_partialSum_identity, add_div]
  dsimp only [u, w] at *
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, sub_div]
  ring

/-- Real-cutoff version of partial summation. -/
theorem logarithmic_mean (a : ArithmeticFunction ℝ) {L : ℝ}
    (ha : Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, a n) / N) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => partialSum (harmonicWeight a) x / Real.log x)
      atTop (𝓝 L) := by
  have hnat := (logarithmic_mean_nat a ha).comp (tendsto_nat_floor_atTop (α := ℝ))
  have hlog : Tendsto (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one ?_).mp
    · exact isEquivalent_nat_floor.log tendsto_id
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact (Real.log_pos hx).ne'
  have ht := hnat.mul hlog
  simp only [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hfloor : (1 : ℝ) < (⌊x⌋₊ : ℝ) := by
    have h : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ x)).mpr hx
    exact_mod_cast (by omega : 1 < ⌊x⌋₊)
  have hnz := (Real.log_pos hfloor).ne'
  simp only [Function.comp_apply, partialSum, Nat.floor_natCast]
  field_simp

end RootMean975
