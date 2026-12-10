import Submission.HN.DyadicEscape
import Submission.HN.PolyCancelShift

/-! # O2.2: polynomial cancellation on the zero dyadic-lift branch

`dyadicPolyMean_tendsto_zero` uses only the character and its zero lift subgroup,
not any continuity of the character or any uniform quantitative escape rate.
`dyadicPolyMean_eq_sum` spells out the right-endpoint convention for use in O3.
-/
open Finset Filter Polynomial ComplexConjugate
open scoped BigOperators Topology
noncomputable section
namespace HNFormal
variable {K : Type*} [Field K]

/-- Distinct translations remove exactly one degree. At degree `n` the coefficient
is the difference of the values of the *linear* polynomial `hasseDeriv n P`. -/
theorem natDegree_sub_dyadic_taylors [CharZero K] (P : K[X]) {n : ℕ} (hd : P.natDegree = n+1)
    {a b : K} (hab : a ≠ b) : (taylor a P - taylor b P).natDegree = n := by
  let D := hasseDeriv n P
  have hd' : D.natDegree = 1 := by simp [D, natDegree_hasseDeriv, hd]
  have hc : D.coeff 1 ≠ 0 := by
    rw [← hd', coeff_natDegree, leadingCoeff_ne_zero]
    intro h; simp [h] at hd'
  have ev (x : K) : D.eval x = D.coeff 1 * x + D.coeff 0 := by
    simpa using congrArg (eval x) (eq_X_add_C_of_natDegree_le_one hd'.le)
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases e : i = n+1
    · subst i; rw [← hd]; simp
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_sub_le _ _)
        (by simp [hd]; omega))
  · rw [coeff_sub, taylor_coeff, taylor_coeff]
    change D.eval a - D.eval b ≠ 0
    rw [ev,ev,add_sub_add_right_eq_sub,← mul_sub]
    exact mul_ne_zero hc (sub_ne_zero.mpr hab)

/-- Complex unit value of an additive `ℝ/ℤ`-valued character. -/
def dyadicPhase (χ : K →+ UnitAddCircle) (x : K) : ℂ := AddCircle.toCircle (χ x)

@[simp] lemma norm_dyadicPhase (χ : K →+ UnitAddCircle) (x : K) : ‖dyadicPhase χ x‖ = 1 :=
  Circle.norm_coe _

@[simp] lemma dyadicPhase_add (χ : K →+ UnitAddCircle) (a b : K) :
    dyadicPhase χ (a+b) = dyadicPhase χ a * dyadicPhase χ b := by
  simp [dyadicPhase, AddCircle.toCircle_add]

@[simp] lemma dyadicPhase_nsmul (χ : K →+ UnitAddCircle) (r : ℕ) (a : K) :
    dyadicPhase χ (r • a) = dyadicPhase χ a ^ r := by
  simp only [dyadicPhase, map_nsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

@[simp] lemma dyadicPhase_sub (χ : K →+ UnitAddCircle) (a b : K) :
    dyadicPhase χ (a-b) = dyadicPhase χ a * conj (dyadicPhase χ b) := by
  simp only [dyadicPhase, sub_eq_add_neg, map_add, map_neg, AddCircle.toCircle_add,
    AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj]

/-- Normalized polynomial character sum on the positive right-endpoint grid. -/
def dyadicPolyMean (χ : K →+ UnitAddCircle) (P : K[X]) : ℕ → ℂ :=
  dyadicGridMean (fun t => dyadicPhase χ (P.eval t))

theorem dyadicPolyMean_eq_sum (χ : K →+ UnitAddCircle) (P : K[X]) (m : ℕ) :
    dyadicPolyMean χ P m = (∑ r ∈ range (2^m),
      (AddCircle.toCircle (χ (P.eval (((r:K)+1)/2^m))) : ℂ)) / (2:ℂ)^m := by
  simp [dyadicPolyMean,dyadicGridMean,dyadicPhase,expect_eq_sum_div_card]

/-- Uniform bound, e.g. for dominated convergence over a character law. -/
theorem norm_dyadicPolyMean_le_one (χ : K →+ UnitAddCircle) (P : K[X]) (m : ℕ) :
    ‖dyadicPolyMean χ P m‖ ≤ 1 :=
  (RCLike.norm_expect_le (K := ℂ)).trans (expect_le (nonempty_range_iff.mpr (by positivity))
    (fun _ _ => (norm_dyadicPhase χ _).le))

private lemma dyadicPolyMean_linear [CharZero K] (χ : K →+ UnitAddCircle) (hzero : HNAudit.dyadicLiftSubgroup χ = ⊥)
    (P : K[X]) (hd : P.natDegree = 1) : Tendsto (dyadicPolyMean χ P) atTop (𝓝 0) := by
  obtain ⟨b,a,hPa⟩ := exists_eq_X_add_C_of_natDegree_le_one hd.le
  have hb : b ≠ 0 := by intro h; simp [hPa,h] at hd
  have hbranch : b ∉ HNAudit.dyadicLiftSubgroup χ := by rwa [hzero, AddSubgroup.mem_bot]
  have hG := HNAudit.dyadic_geometric_mean_zero (fun m : ℕ => χ (b/2^m))
    (HNAudit.character_dyadic_escape χ b hbranch)
  have eqD (m : ℕ) : dyadicPolyMean χ P m = dyadicPhase χ (a+b/2^m) *
      ((∑ r ∈ range (2^m), dyadicPhase χ (b/2^m)^r) / (2:ℂ)^m) := by
    have point (r : ℕ) : P.eval (((r:K)+1)/2^m) = (a+b/2^m) + r • (b/2^m) := by
      rw [hPa]; simp [nsmul_eq_mul]; ring
    simp only [dyadicPolyMean, dyadicGridMean, expect_eq_sum_div_card, card_range, Nat.cast_pow,
      Nat.cast_ofNat, point, dyadicPhase_add, dyadicPhase_nsmul, ← mul_sum, mul_div_assoc]
  rw [tendsto_zero_iff_norm_tendsto_zero] at hG ⊢
  exact hG.congr (fun m => by rw [eqD, norm_mul, norm_dyadicPhase, one_mul]; rfl)

/-- **O2.2.** Every positive-degree polynomial over a characteristic-zero field cancels on
right-endpoint dyadic grids for every character whose real dyadic-lift subgroup is zero. -/
theorem dyadicPolyMean_tendsto_zero [CharZero K] (χ : K →+ UnitAddCircle)
    (hzero : HNAudit.dyadicLiftSubgroup χ = ⊥) (P : K[X]) (hP : 0 < P.natDegree) :
    Tendsto (dyadicPolyMean χ P) atTop (𝓝 0) := by
  suffices aux : ∀ n : ℕ, ∀ p : K[X], p.natDegree = n+1 →
      Tendsto (dyadicPolyMean χ p) atTop (𝓝 0) from aux (P.natDegree-1) P (by omega)
  intro n
  induction n with
  | zero => exact fun p hd => dyadicPolyMean_linear χ hzero p hd
  | succ n ih =>
    intro p hd
    apply dyadicGridMean_tendsto_zero_of_shift_correlations (fun x => dyadicPhase χ (p.eval x))
      (fun _ => norm_dyadicPhase ..)
    intro M j k hjk
    let a := (j:K)/2^M
    let b := (k:K)/2^M
    have hpow : (2:K)^M ≠ 0 := pow_ne_zero _ (by norm_num)
    have hab : a ≠ b := fun e => hjk (Nat.cast_inj.mp ((div_left_inj' hpow).mp e))
    have limit := ih (taylor a p - taylor b p) (natDegree_sub_dyadic_taylors p hd hab)
    exact limit.congr (fun m => by simp [dyadicPolyMean, eval_sub, taylor_eval, a, b])

/-- Fully unfolded complex-sum formulation of O2.2, with no grid-average notation. -/
theorem dyadic_poly_cancel [CharZero K] (χ : K →+ UnitAddCircle)
    (hzero : HNAudit.dyadicLiftSubgroup χ = ⊥) (P : K[X]) (hP : 0 < P.natDegree) :
    Tendsto (fun m : ℕ => (∑ r ∈ range (2^m),
      (AddCircle.toCircle (χ (P.eval (((r:K)+1) / 2^m))) : ℂ)) / (2:ℂ)^m) atTop (𝓝 0) := by
  simpa only [← dyadicPolyMean_eq_sum] using dyadicPolyMean_tendsto_zero χ hzero P hP

section Laws
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurable_phase_at (χ : Ω → K →+ UnitAddCircle)
    (hm : ∀ x, Measurable (fun ω => χ ω x)) (x : K) : Measurable (fun ω => dyadicPhase (χ ω) x) :=
  (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable.comp (hm x)

/-- Finite-law version in the order used by O3: take the character integral **at each grid
point**, then average. Only coordinate measurability and a.e. zero lift subgroup are needed. -/
theorem dyadic_poly_cancel_integral [CharZero K] (μ : Measure Ω) [IsFiniteMeasure μ]
    (χ : Ω → K →+ UnitAddCircle) (hm : ∀ x, Measurable (fun ω => χ ω x))
    (hzero : ∀ᵐ ω ∂μ, HNAudit.dyadicLiftSubgroup (χ ω) = ⊥) (P : K[X]) (hP : 0 < P.natDegree) :
    Tendsto (fun m : ℕ => (∑ r ∈ range (2^m), ∫ ω,
      (AddCircle.toCircle (χ ω (P.eval (((r:K)+1) / 2^m))) : ℂ) ∂μ) / (2:ℂ)^m) atTop (𝓝 0) := by
  have hi (x : K) : Integrable (fun ω => dyadicPhase (χ ω) x) μ :=
    Integrable.of_bound (measurable_phase_at χ hm x).aestronglyMeasurable 1
      (.of_forall fun _ => (norm_dyadicPhase ..).le)
  have hmeas (m : ℕ) : Measurable (fun ω => dyadicPolyMean (χ ω) P m) := by
    simp only [dyadicPolyMean_eq_sum]
    exact ((range (2^m)).measurable_fun_sum (fun _ _ => measurable_phase_at χ hm _)).div_const _
  have limit : Tendsto (fun m => ∫ ω, dyadicPolyMean (χ ω) P m ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℂ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1) (fun m => (hmeas m).aestronglyMeasurable)
      (integrable_const _) (fun m => .of_forall fun ω => norm_dyadicPolyMean_le_one (χ ω) P m)
      (hzero.mono fun ω h => dyadicPolyMean_tendsto_zero (χ ω) h P hP)
  rw [integral_zero] at limit
  exact limit.congr fun m => by
    simp only [dyadicPolyMean_eq_sum, integral_div]
    exact congrArg (fun z : ℂ => z/(2:ℂ)^m) (integral_finsetSum (range (2^m))
      (f := fun r ω => dyadicPhase (χ ω) (P.eval (((r:K)+1)/2^m))) (fun _ _ => hi _))
end Laws

end HNFormal
