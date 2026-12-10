import Submission.PlaceShift

/-! # Absolute convergence of a separable complex algebraic power series

The sum of the weighted norms of the coefficients of degree `< n` is a submultiplicative
seminorm. For a shifted equation `B = b + X R(X,B)` it remains uniformly bounded in `n`
on a sufficiently small positive radius. Hence the original formal Taylor series converges.
-/

noncomputable section
open Polynomial Finset
open scoped PowerSeries NNReal ENNReal

namespace Erdos104.PlaceShift

/-- Absolute coefficient norm truncated just before `N`. -/
def jetNorm (r : ℝ≥0) (N : ℕ) (f : ℂ⟦X⟧) : ℝ≥0 :=
  ∑ i ∈ range N, ‖PowerSeries.coeff i f‖₊ * r^i

lemma jetNorm_add (r : ℝ≥0) (N : ℕ) (f g : ℂ⟦X⟧) :
    jetNorm r N (f+g) ≤ jetNorm r N f + jetNorm r N g := by
  rw [jetNorm, jetNorm, jetNorm, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [map_add, ← add_mul]; gcongr; exact nnnorm_add_le ..

lemma jetNorm_mul (r : ℝ≥0) (N : ℕ) (f g : ℂ⟦X⟧) :
    jetNorm r N (f*g) ≤ jetNorm r N f * jetNorm r N g := by
  let F (i : ℕ) := ‖PowerSeries.coeff i f‖₊ * r^i
  let G (j : ℕ) := ‖PowerSeries.coeff j g‖₊ * r^j
  change (∑ i ∈ range N, ‖PowerSeries.coeff i (f*g)‖₊ * r^i) ≤
    (∑ i ∈ range N, F i) * ∑ j ∈ range N, G j
  calc
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range (i+1), F j * G (i-j) := by
      apply sum_le_sum; intro i hi
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      calc
        _ ≤ (∑ j ∈ range (i+1), ‖PowerSeries.coeff j f * PowerSeries.coeff (i-j) g‖₊) * r^i := by
          gcongr; apply nnnorm_sum_le
        _ = _ := by
          rw [sum_mul]; apply sum_congr rfl; intro j hj
          have hj' : j ≤ i := by simpa using hj
          simp only [F,G, nnnorm_mul]
          rw [show r^i = r^j * r^(i-j) by rw [←pow_add, show j+(i-j)=i by omega]]; ring
    _ = ∑ i ∈ range N, ∑ j ∈ range (N-i), F i * G j := sum_range_diag_flip N (fun i j => F i * G j)
    _ ≤ _ := by
      rw [sum_mul]; apply sum_le_sum; intro i hi; rw [mul_sum]
      exact sum_le_sum_of_subset (range_subset_range.mpr (Nat.sub_le ..))

lemma jetNorm_C (r : ℝ≥0) (N : ℕ) (a : ℂ) : jetNorm r N (PowerSeries.C a) ≤ ‖a‖₊ := by
  cases N with
  | zero => simp [jetNorm]
  | succ n => simp [jetNorm, sum_range_succ', PowerSeries.coeff_C]

lemma jetNorm_X_mul (r : ℝ≥0) (N : ℕ) (f : ℂ⟦X⟧) :
    jetNorm r (N+1) (PowerSeries.X*f) = r * jetNorm r N f := by
  rw [jetNorm, jetNorm, sum_range_succ', mul_sum]
  simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul, PowerSeries.constantCoeff_X, zero_mul, nnnorm_zero, add_zero]
  simp [pow_succ, mul_comm, mul_assoc]

lemma jetNorm_one (r : ℝ≥0) (N : ℕ) : jetNorm r N 1 ≤ 1 := by
  simpa using jetNorm_C r N 1

lemma jetNorm_pow (r : ℝ≥0) (N : ℕ) (f : ℂ⟦X⟧) (j : ℕ) :
    jetNorm r N (f^j) ≤ (jetNorm r N f)^j := by
  induction j with
  | zero => simpa using jetNorm_one r N
  | succ j ih => simpa only [pow_succ] using (jetNorm_mul r N (f^j) f).trans (by gcongr)

/-- A numerical majorant for a polynomial's norm on the closed unit disc. -/
def pbound (p : ℂ[X]) := ∑ i ∈ p.support, ‖p.coeff i‖₊

lemma jetNorm_coe (p : ℂ[X]) {r : ℝ≥0} (hr : r ≤ 1) (N : ℕ) :
    jetNorm r N p.toPowerSeries ≤ pbound p := by
  calc jetNorm r N p.toPowerSeries ≤ ∑ i ∈ range N, ‖p.coeff i‖₊ := by
         unfold jetNorm; apply sum_le_sum; intro i hi; rw [coeff_coe]
         exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hr)
       _ ≤ pbound p := sum_le_sum_of_ne_zero (fun i _ hi => mem_support_iff.mpr (by simpa using hi))

/-- Uniform bivariate polynomial bound whenever the jet norm of the argument is bounded. -/
lemma jetNorm_eval_bound (p : ℂ[X][X]) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (r : ℝ≥0), r ≤ 1 → ∀ f : ℂ⟦X⟧,
      jetNorm r N f ≤ M → jetNorm r N (atBranch p f) ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C,hC⟩ := hp; obtain ⟨D,hD⟩ := hq
    exact ⟨C+D, fun N r hr f hf => by
      simpa only [atBranch, eval₂_add] using (jetNorm_add r N (atBranch p f) (atBranch q f)).trans
        (add_le_add (hC N r hr f hf) (hD N r hr f hf))⟩
  | monomial j a =>
    exact ⟨pbound a * M^j, fun N r hr f hf => by
      simpa only [atBranch, eval₂_monomial, coeToPowerSeries.ringHom_apply] using
        (jetNorm_mul r N a.toPowerSeries (f^j)).trans
          (mul_le_mul' (jetNorm_coe a hr N) ((jetNorm_pow r N f j).trans (by gcongr)))⟩

/-- The shifted, `X`-contractive formal equation has bounded jets at some positive radius. -/
lemma bounded_of_shift (b : ℂ) (R : ℂ[X][X]) (B : ℂ⟦X⟧)
    (hB : B = PowerSeries.C b + PowerSeries.X * atBranch R B) :
    ∃ r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ ∀ N, jetNorm r N B ≤ ‖b‖₊ + 1 := by
  obtain ⟨D,hD⟩ := jetNorm_eval_bound R (‖b‖₊+1)
  let r := (1+D)⁻¹
  have hd : 0 < 1+D := by positivity
  have hr : r ≤ 1 := by dsimp [r]; rw [inv_le_one₀ hd]; simp
  have hs : r*D ≤ 1 := by
    calc r*D ≤ r*(1+D) := by gcongr; simp
         _ = 1 := inv_mul_cancel₀ hd.ne'
  refine ⟨r, inv_pos.mpr hd, hr, ?_⟩
  intro N; induction N with
  | zero => simp [jetNorm]
  | succ N ih =>
    calc jetNorm r (N+1) B = jetNorm r (N+1) (PowerSeries.C b + PowerSeries.X*atBranch R B) :=
           congrArg (jetNorm r _) hB
         _ ≤ jetNorm r _ (PowerSeries.C b) + jetNorm r _ (PowerSeries.X*atBranch R B) := jetNorm_add ..
         _ ≤ ‖b‖₊ + 1 := by
           rw [jetNorm_X_mul]; exact add_le_add (jetNorm_C ..) ((mul_le_mul_of_nonneg_left (hD N r hr B ih) (by positivity)).trans hs)

/-- A formal algebraic power series whose partial derivative does not vanish at the selected
branch has positive complex radius of convergence. -/
theorem separable_summable (P : ℂ[X][X]) (y : ℂ⟦X⟧) (hroot : atBranch P y = 0)
    (hsep : atBranch P.derivative y ≠ 0) :
    ∃ r : ℝ≥0, 0 < r ∧ Summable (fun i => ‖PowerSeries.coeff i y‖ * (r:ℝ)^i) := by
  obtain ⟨A,k,B,b,R,hy,hB⟩ := separable_shift P y hroot hsep
  obtain ⟨r,hr1,hr2,hr⟩ := bounded_of_shift b R B hB
  have hX := jetNorm_coe ((X:ℂ[X])^k) hr2
  refine ⟨r,hr1, summable_of_sum_range_le (fun _ => by positivity)
    (c := (↑(pbound ((X:ℂ[X])^k) * (‖b‖₊+1) + pbound A) : ℝ)) (fun N => ?_)⟩
  suffices h : jetNorm r N y ≤ pbound ((X:ℂ[X])^k) * (‖b‖₊+1) + pbound A by
    simpa [jetNorm] using NNReal.coe_le_coe.mpr h
  rw [hy]; apply (jetNorm_add ..).trans; apply add_le_add _ (jetNorm_coe A hr2 N)
  apply (jetNorm_mul ..).trans; apply mul_le_mul' _ (hr N)
  simpa using hX N

/-- The convergent sum of the original formal series. -/
abbrev circleSeries (y : ℂ⟦X⟧) : FormalMultilinearSeries ℂ ℂ ℂ :=
  .ofScalars ℂ (fun i => PowerSeries.coeff i y)

theorem separable_analytic (P : ℂ[X][X]) (y : ℂ⟦X⟧) (hroot : atBranch P y = 0)
    (hsep : atBranch P.derivative y ≠ 0) :
    HasFPowerSeriesAt (circleSeries y).sum (circleSeries y) 0 := by
  obtain ⟨r,hr,hs⟩ := separable_summable P y hroot hsep
  apply FormalMultilinearSeries.hasFPowerSeriesOnBall _ _ |>.hasFPowerSeriesAt
  apply lt_of_lt_of_le (show (0 : ℝ≥0∞) < ↑r by exact_mod_cast hr)
  exact FormalMultilinearSeries.le_radius_of_summable_norm _ (by simpa [circleSeries] using hs)

end Erdos104.PlaceShift
