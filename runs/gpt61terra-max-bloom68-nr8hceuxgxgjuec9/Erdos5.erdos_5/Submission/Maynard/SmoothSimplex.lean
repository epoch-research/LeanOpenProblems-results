import Submission.Maynard.SmoothProfile

/-!
# Smooth simplex-supported approximants

A smooth cutoff at the simplex face and the smoothed one-dimensional
profile give globally `C∞` functions supported in the unit simplex.  They
agree eventually with the explicit step witness at every regular point.
The estimates and convergence are valid in every positive finite dimension.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace Maynard.SmoothSimplex

open Maynard.VariationalStep Maynard.SimplexTest Maynard.SimplexScale
open Maynard.PiecewiseTest Maynard.SmoothProfile

/-- A globally smooth approximation of the scaled simplex witness. -/
noncomputable def smoothF (n k : ℕ) (x : Fin k → ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * (1 - ∑ i, x i)) *
    ∏ i, smoothG n ((k : ℝ) * x i)

/-- The approximant is globally smooth to every finite order and `C∞`. -/
theorem smoothF_contDiff (n k : ℕ) (r : ℕ∞) : ContDiff ℝ r (smoothF n k) := by
  unfold smoothF
  apply ContDiff.mul
  · apply Real.smoothTransition.contDiff.comp
    have hs : ContDiff ℝ r (fun x : Fin k → ℝ => ∑ i, x i) := by
      exact ContDiff.sum (fun i hi => by fun_prop)
    exact contDiff_const.mul (contDiff_const.sub hs)
  · apply contDiff_prod
    intro i hi
    apply (smoothG_contDiff n r).comp
    fun_prop

/-- A uniform-in-`n` pointwise bound.  It need not be numerically sharp. -/
theorem smoothF_bounds (n k : ℕ) (x : Fin k → ℝ) :
    0 ≤ smoothF n k x ∧ smoothF n k x ≤ (7 : ℝ) ^ k := by
  have hp0 : 0 ≤ ∏ i : Fin k, smoothG n ((k : ℝ) * x i) :=
    Finset.prod_nonneg (fun i hi => (smoothG_bounds n _).1)
  have hp : (∏ i : Fin k, smoothG n ((k : ℝ) * x i)) ≤ (7 : ℝ) ^ k := by
    calc
      _ ≤ ∏ _i : Fin k, (7 : ℝ) := by
        apply Finset.prod_le_prod
        · intro i hi
          exact (smoothG_bounds n _).1
        · intro i hi
          exact (smoothG_bounds n _).2
      _ = (7 : ℝ) ^ k := by simp
  unfold smoothF
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) hp0
  · calc
      _ ≤ 1 * (∏ i : Fin k, smoothG n ((k : ℝ) * x i)) :=
        mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) hp0
      _ = _ := one_mul _
      _ ≤ _ := hp

/-- In fact the disjoint profile bumps give the sharp uniform bound one. -/
theorem smoothF_le_one (n k : ℕ) (x : Fin k → ℝ) : smoothF n k x ≤ 1 := by
  have hp0 : 0 ≤ ∏ i : Fin k, smoothG n ((k : ℝ) * x i) :=
    Finset.prod_nonneg (fun i hi => (smoothG_bounds n _).1)
  have hp : (∏ i : Fin k, smoothG n ((k : ℝ) * x i)) ≤ 1 :=
    Finset.prod_le_one (fun i hi => (smoothG_bounds n _).1)
      (fun i hi => smoothG_le_one n _)
  unfold smoothF
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) hp0).trans (by simpa using hp)

/-- The approximants are supported inside the unit simplex. -/
theorem support_smoothF_subset_simplex {k : ℕ} (hk : 0 < k) (n : ℕ) :
    Function.support (smoothF n k) ⊆ simplex k := by
  classical
  intro x hx
  have hne : smoothF n k x ≠ 0 := Function.mem_support.mp hx
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hcut : Real.smoothTransition (((n : ℝ) + 1) * (1 - ∑ i, x i)) ≠ 0 := by
    intro hz
    apply hne
    simp [smoothF, hz]
  have hsum : (∑ i, x i) ≤ 1 := by
    by_contra hn
    have hn' : 1 < ∑ i, x i := lt_of_not_ge hn
    apply hcut
    apply Real.smoothTransition.zero_of_nonpos
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hcoord (i : Fin k) : 0 ≤ x i := by
    by_contra hn
    have hn' : x i ≤ 0 := le_of_not_ge hn
    have hz : smoothG n ((k : ℝ) * x i) = 0 :=
      smoothG_zero_of_nonpos n (mul_nonpos_of_nonneg_of_nonpos hkr.le hn')
    have hp : (∏ j : Fin k, smoothG n ((k : ℝ) * x j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    exact hne (by simp [smoothF, hp])
  exact ⟨hcoord, hsum⟩

/-- Smooth approximants preserve the symmetry of the original product test. -/
theorem smoothF_insertNth_eq_cons (n m : ℕ) (i : Fin (m + 1)) (t : ℝ)
    (x : Fin m → ℝ) :
    smoothF n (m + 1) (i.insertNth t x) = smoothF n (m + 1) (Fin.cons t x) := by
  classical
  have hs : (∑ j : Fin (m + 1), (i.insertNth t x : Fin (m + 1) → ℝ) j) =
      (∑ j : Fin (m + 1), (Fin.cons t x : Fin (m + 1) → ℝ) j) := by
    rw [Fin.sum_insertNth, Fin.sum_univ_succ]
    simp
  have hp : (∏ j : Fin (m + 1), smoothG n (((m + 1 : ℕ) : ℝ) *
          (i.insertNth t x : Fin (m + 1) → ℝ) j)) =
      (∏ j : Fin (m + 1), smoothG n (((m + 1 : ℕ) : ℝ) *
          (Fin.cons t x : Fin (m + 1) → ℝ) j)) := by
    rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succ]
    simp
  unfold smoothF
  rw [hs, hp]

/-- At every regular point the smooth approximants eventually coincide with
the step witness, not merely converge to it. -/
theorem eventually_smoothF_eq_F {k : ℕ} (hk : 0 < k) {x : Fin k → ℝ}
    (hx : Regular k x) : ∀ᶠ n : ℕ in atTop, smoothF n k x = F k x := by
  classical
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hg : ∀ᶠ n : ℕ in atTop, ∀ i : Fin k,
      smoothG n ((k : ℝ) * x i) = g ((k : ℝ) * x i) := by
    apply Filter.eventually_all.mpr
    intro i
    apply eventually_smoothG_eq_g
    · intro j; exact (hx.2 i j).1
    · intro j; exact (hx.2 i j).2
  have hscaled : (∑ i : Fin k, ((k : ℝ) • x) i) = (k : ℝ) * ∑ i, x i := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rcases lt_or_gt_of_ne hx.1 with hs | hs
  · have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (1 - ∑ i, x i)) atTop atTop :=
      (tendsto_mul_const_atTop_of_pos (sub_pos.mpr hs)).2 htop
    have hcond : (∑ i : Fin k, ((k : ℝ) • x) i) ≤ (k : ℝ) := by
      rw [hscaled]
      nlinarith
    have hcond' : (∑ i : Fin k, (k : ℝ) * x i) ≤ (k : ℝ) := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hcond
    filter_upwards [hg, (tendsto_atTop.1 ht) 1] with n hn hn'
    simp only [smoothF, F, test, Pi.smul_apply, smul_eq_mul, hcond', if_true,
      Real.smoothTransition.one_of_one_le hn', one_mul]
    exact Finset.prod_congr rfl (fun i hi => hn i)
  · have hcond : ¬ (∑ i : Fin k, ((k : ℝ) • x) i) ≤ (k : ℝ) := by
      rw [hscaled]
      nlinarith
    have hcond' : ¬ (∑ i : Fin k, (k : ℝ) * x i) ≤ (k : ℝ) := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hcond
    filter_upwards [] with n
    have hz : Real.smoothTransition (((n : ℝ) + 1) * (1 - ∑ i, x i)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    simp only [smoothF, F, test, Pi.smul_apply, smul_eq_mul, hcond', if_false, hz, zero_mul]

/-- Pointwise convergence holds almost everywhere in finite-dimensional
Lebesgue measure. -/
theorem ae_tendsto_smoothF {k : ℕ} (hk : 0 < k) :
    ∀ᵐ x : Fin k → ℝ, Tendsto (fun n : ℕ => smoothF n k x) atTop (𝓝 (F k x)) := by
  filter_upwards [ae_regular hk] with x hx
  have heq : (fun n : ℕ => smoothF n k x) =ᶠ[atTop] (fun _ => F k x) :=
    eventually_smoothF_eq_F hk hx
  exact Tendsto.congr' heq.symm tendsto_const_nhds

#print axioms smoothF_contDiff
#print axioms smoothF_bounds
#print axioms support_smoothF_subset_simplex
#print axioms smoothF_insertNth_eq_cons
#print axioms eventually_smoothF_eq_F
#print axioms ae_tendsto_smoothF

end Maynard.SmoothSimplex
