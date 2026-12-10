import Submission.E101.Stationary.StripKernel
import Submission.E101.Stationary.StripScale

/-! # The sampler for bounded, signed, measurable static mark tests -/

namespace E101.Stationary
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

/-- No topology on marks, no uniform bound over different tests. -/
structure StripWeight (A : Type*) [MeasurableSpace A] where
  val : A → ℝ
  measurable : Measurable val
  bound : ℝ
  abs_le : ∀ z, |val z| ≤ bound

instance : CoeFun (StripWeight A) (fun _ => A → ℝ) := ⟨StripWeight.val⟩

namespace StripWeight
variable (w : StripWeight A)

def pos (z : A) : ℝ≥0∞ := ENNReal.ofReal (w z)
def neg (z : A) : ℝ≥0∞ := ENNReal.ofReal (-w z)

theorem measurable_pos : Measurable w.pos := w.measurable.ennreal_ofReal
theorem measurable_neg : Measurable w.neg := w.measurable.neg.ennreal_ofReal

theorem pos_le (z : A) : w.pos z ≤ ENNReal.ofReal w.bound :=
  ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (w.abs_le z))
theorem neg_le (z : A) : w.neg z ≤ ENNReal.ofReal w.bound :=
  ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (w.abs_le z))

/-- In particular any measurable *set* of marks can be tested; not just a
continuity set for the marginal. -/
def indicator (s : Set A) (hs : MeasurableSet s) : StripWeight A where
  val := s.indicator fun _ => 1
  measurable := measurable_const.indicator hs
  bound := 1
  abs_le z := by by_cases h : z ∈ s <;> simp [h]

end StripWeight

/-- Actual signed integral over a strip in a single sample. -/
def stripIntegral (m : Measure (ℝ × A)) (w : A → ℝ) (a b : ℝ) : ℝ :=
  ∫ p in offsetSlab a b, w p.2 ∂m

theorem stripIntegral_eq_parts (m : Measure (ℝ × A)) (w : StripWeight A) {a b : ℝ}
    (hfin : m (offsetSlab a b) < ∞) : stripIntegral m w a b =
      (stripMass m w.pos a b).toReal - (stripMass m w.neg a b).toReal := by
  apply integral_eq_lintegral_pos_part_sub_lintegral_neg_part
  exact m.integrableOn_of_bounded hfin.ne (w.measurable.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun p => w.abs_le p.2)

variable [AddAction (ℤ × ℤ) Ω] {μ : Measure Ω} {ν : Kernel Ω (ℝ × A)} {v : A → ℝ}

namespace IsStripKernel
variable (K : IsStripKernel μ ν v) (w : StripWeight A)
include K

def posCounts : StripCounts μ := K.counts w.measurable_pos ENNReal.ofReal_lt_top w.pos_le
def negCounts : StripCounts μ := K.counts w.measurable_neg ENNReal.ofReal_lt_top w.neg_le

theorem stripIntegral_ae (a b : ℝ) : ∀ᵐ x ∂μ, stripIntegral (ν x) w a b =
    (K.posCounts w).count a b x - (K.negCounts w).count a b x :=
  (K.ae_finite a b).mono fun x hx => stripIntegral_eq_parts (ν x) w hx

theorem integrable_stripIntegral (a b : ℝ) : Integrable (fun x => stripIntegral (ν x) w a b) μ :=
  (((K.posCounts w).integrable_count a b).sub ((K.negCounts w).integrable_count a b)).congr ((K.stripIntegral_ae w a b).mono fun _ hx => hx.symm)

theorem integral_markMarginal_eq : (∫ z, w z ∂stripMarkMarginal μ ν) = (K.posCounts w).mean - (K.negCounts w).mean := by
  let _ := K.finite_markMarginal
  have hi : Integrable w.val (stripMarkMarginal μ ν) :=
    .of_bound w.measurable.aestronglyMeasurable w.bound (ae_of_all _ w.abs_le)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, StripCounts.mean_eq_lintegral, StripCounts.mean_eq_lintegral]
  exact congrArg₂ (· - ·) (congrArg ENNReal.toReal (lintegral_stripMarkMarginal μ ν w.measurable_pos))
    (congrArg ENNReal.toReal (lintegral_stripMarkMarginal μ ν w.measurable_neg))

/-- The integral against the limiting mark marginal is exactly the expected
weighted count on the original unit strip, with no normalization to a
probability measure on marks. -/
theorem unit_mean_eq : (∫ x, stripIntegral (ν x) w 0 1 ∂μ) = ∫ z, w z ∂stripMarkMarginal μ ν := by
  rw [integral_congr_ae (K.stripIntegral_ae w 0 1), integral_sub ((K.posCounts w).integrable_count 0 1)
    ((K.negCounts w).integrable_count 0 1), K.integral_markMarginal_eq]; rfl

variable [MeasurableConstVAdd (ℤ × ℤ) Ω] [IsProbabilityMeasure μ]
variable (h : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
include h

/-- The full real-scale L¹ strip sampler, for a signed static mark weight. -/
theorem tendsto_stripIntegral {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun R : ℝ => ∫ x, |stripIntegral (ν x) w (a*R) (b*R) / R -
      (b-a) * (∫ z, w z ∂stripMarkMarginal μ ν)| ∂μ) atTop (𝓝 0) := by
  let P := K.posCounts w
  let N := K.negCounts w
  have lim (C : StripCounts μ) := (tendsto_L1_iff_integral_abs_sub
    (fun R => (C.integrable_scaled a b R).coeFn_toL1) (integrable_const ((b-a)*C.mean) (μ := μ)).coeFn_toL1).2 (C.tendsto_scaled h hab)
  apply (tendsto_L1_iff_integral_abs_sub _ _).1 ((lim P).sub (lim N))
  · intro R
    refine (Lp.coeFn_sub _ _).trans (((P.integrable_scaled a b R).coeFn_toL1.sub (N.integrable_scaled a b R).coeFn_toL1).trans ?_)
    filter_upwards [K.stripIntegral_ae w (a*R) (b*R)] with x hx
    simp only [Pi.sub_apply, StripCounts.scaled, hx, sub_div, P, N]
  · refine (Lp.coeFn_sub _ _).trans
      (((integrable_const ((b-a)*P.mean) (μ := μ)).coeFn_toL1.sub (integrable_const ((b-a)*N.mean) (μ := μ)).coeFn_toL1).trans ?_)
    exact ae_of_all _ fun _ => by simp only [Pi.sub_apply, K.integral_markMarginal_eq w, mul_sub, P, N]

/-- Simultaneous convergence of the actual signed observations, including
rational intervals and countable families of measurable mark sets. -/
theorem exists_stripIntegral_subseq {J : Type*} [Countable J] (W : J → StripWeight A) {a b : J → ℝ}
    (hab : ∀ j, a j ≤ b j) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ j,
      Tendsto (fun n => stripIntegral (ν x) (W j) (a j * R (k n)) (b j * R (k n)) / R (k n)) atTop
        (𝓝 ((b j-a j) * ∫ z, W j z ∂stripMarkMarginal μ ν)) :=
  exists_subseq_ae_countable_of_integral_abs (fun j n => (K.integrable_stripIntegral (W j) (a j * R n) (b j * R n)).div_const _)
    (fun _ => integrable_const _) (fun j => (K.tendsto_stripIntegral (W j) h (hab j)).comp hR)

end IsStripKernel
end
end E101.Stationary
