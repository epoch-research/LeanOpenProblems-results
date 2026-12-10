import Submission.HNSix.MomentKernel
import Submission.HNSix.AngularFiber

/-! # Fiber equality and Fourier moments of soft labels -/

namespace HNSix.MomentTrace
open MeasureTheory MeasureTheory.Measure Set PowerSeries

/-- Rotation through sixty degrees. -/
noncomputable def sixthTurn : Circle := Circle.exp (Real.pi / 3)

/-- A Borel soft color which flips under a sixth-turn. All label constraints
except Borel measurability may hold only Haar-almost everywhere. -/
structure SoftLabel (A : Circle → ℝ) : Prop where
  measurable : Measurable A
  bounds : ∀ᵐ u, A u ∈ Icc (0 : ℝ) 1
  flip : ∀ᵐ u, A (sixthTurn*u) = 1 - A u

variable {A D : Circle → ℝ}

lemma SoftLabel.integrable (h : SoftLabel A) : Integrable A := by
  apply Integrable.of_bound h.measurable.aestronglyMeasurable 1
  filter_upwards [h.bounds] with u hu using (abs_of_nonneg hu.1).trans_le hu.2

lemma SoftLabel.half_mean (h : SoftLabel A) : (∫ u, A u) = 1/2 := by
  have e := (integral_mul_left_eq_self A sixthTurn (μ := volume)).symm.trans (integral_congr_ae h.flip)
  rw [integral_sub (integrable_const _) h.integrable] at e
  simp only [integral_const, probReal_univ, one_smul] at e
  linarith

lemma SoftLabel.third_turn (h : SoftLabel A) : ∀ᵐ u, A ((sixthTurn*sixthTurn)*u) = A u := by
  have h2 := (measurePreserving_mul_left volume sixthTurn).quasiMeasurePreserving.ae h.flip
  filter_upwards [h.flip,h2] with u h₁ h₂
  rw [mul_assoc, h₂, h₁]; ring

private lemma third_primitive : IsPrimitiveRoot (((sixthTurn * sixthTurn : Circle) : ℂ)) 3 := by
  rw [sixthTurn, ← Circle.exp_add, Circle.coe_exp]
  convert! Complex.isPrimitiveRoot_exp 3 (by decide) using 2; push_cast; ring

variable {r : Circle → Fin 3 → Circle} {s : Circle → ℝ}

/-- Off-diagonal inequalities and equal marginal means force agreement at all
three roots simultaneously. This also recovers `D = A` almost everywhere. -/
theorem ae_fiber_labels (H : RootWeights r s) (hstat : rootLaw r s = volume)
    (hA : SoftLabel A) (hD : SoftLabel D)
    (hoff : ∀ᵐ u, ∀ i j, i ≠ j → A (r u i) ≤ D (r u j)) :
    ∀ᵐ u, ∀ i, A (r u i) = A u ∧ D (r u i) = A u := by
  let W : Circle → AngularFiber.Slots := fun u i => s (r u i)
  let V (f : Circle → ℝ) (u : Circle) : AngularFiber.Slots := fun i => f (r u i)
  have dot_eq f u : AngularFiber.dot (W u) (V f u) = transfer r s f u := by
    rw [transfer, Fin.sum_univ_three]; rfl
  have hiA := H.integral_transfer hstat hA.integrable
  have hiD := H.integral_transfer hstat hD.integrable
  have hc := AngularFiber.ae_common volume W (V A) (V D) (by
    filter_upwards [hoff] with u hu
    exact ⟨by simpa only [W, Fin.sum_univ_three] using H.total u, fun i => H.weight_lt_half _, hu⟩)
    (by simpa only [dot_eq] using hiA.1) (by simpa only [dot_eq] using hiD.1) (by
    simp only [dot_eq, hiD.2, hiA.2, hD.half_mean, hA.half_mean])
  filter_upwards [hc] with u hu i
  simpa only [V, H.root_zero] using hu i

/-- Moment of a real label tested against a power of a circle-valued map. -/
noncomputable def moment (A : Circle → ℝ) (g : Circle → Circle) (n : ℕ) : ℂ :=
  ∫ u, (A u : ℂ) * (g u : ℂ)^n

lemma integrable_moment {A : Circle → ℝ} (hA : Integrable A) {g : Circle → Circle}
    (hg : Continuous g) (n : ℕ) : Integrable fun u => (A u : ℂ) * (g u : ℂ)^n := by
  apply hA.ofReal.mul_bdd (c := 1) ((continuous_subtype_val.comp hg).pow n).aestronglyMeasurable
  exact .of_forall fun u => by
    change ‖(g u : ℂ)^n‖ ≤ 1
    simp [norm_pow, Circle.norm_coe]

/-- Rotation through 120 degrees kills the ordinary moments outside `3ℕ`. -/
theorem SoftLabel.moment_eq_zero (h : SoftLabel A) {n : ℕ} (hn : ¬ 3 ∣ n) : moment A id n = 0 := by
  let ζ := sixthTurn * sixthTurn
  have he : moment A id n = (ζ : ℂ)^n * moment A id n := calc
    _ = ∫ u : Circle, (A (ζ*u) : ℂ) * ((ζ*u : Circle) : ℂ)^n :=
      (integral_mul_left_eq_self (μ := volume) (fun u : Circle => (A u : ℂ)*(u : ℂ)^n) ζ).symm
    _ = ∫ u : Circle, (ζ : ℂ)^n * ((A u : ℂ)*(u : ℂ)^n) := by
      apply integral_congr_ae
      filter_upwards [h.third_turn] with u hu
      change A (ζ*u) = A u at hu
      rw [hu, Circle.coe_mul, mul_pow]; ring
    _ = _ := integral_const_mul _ _
  have hz : ((ζ : ℂ)^n - 1) * moment A id n = 0 := by linear_combination -he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr fun he => hn ((third_primitive.pow_eq_one_iff_dvd n).mp he))

/-- The transferred weighted moments. No pullback of an `L²` function and no
choice of a representative on the space of fibers are used. -/
theorem moment_relation (H : RootWeights r s) (hstat : rootLaw r s = volume)
    {B : Circle → Circle} {P : PowerSeries ℂ} (hB : Continuous B) (hm : RootMoments r s B P)
    (hi : Integrable A) (hc : ∀ᵐ u, ∀ i, A (r u i) = A u) (n : ℕ) :
    moment A id n = ∑ k ∈ Finset.range (n/2+1), coeff n (P^k) * moment A B k := by
  let f := fun z : Circle => (A z : ℂ) * (z : ℂ)^n
  have hf : Integrable f := integrable_moment hi continuous_id n
  calc
    moment A id n = ∫ u, transfer r s f u := (H.integral_transfer hstat hf).2.symm
    _ = ∫ u, ∑ k ∈ Finset.range (n/2+1), coeff n (P^k) * ((A u : ℂ)*(B u : ℂ)^k) := by
      apply integral_congr_ae
      filter_upwards [hc] with u hu
      calc
        transfer r s f u = (A u : ℂ) * ∑ i, (s (r u i) : ℂ) * (r u i : ℂ)^n := by
          rw [transfer, Finset.mul_sum]; apply Finset.sum_congr rfl
          intro i _; simp only [f, Complex.real_smul, hu]; ring
        _ = _ := by rw [hm u n, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ = _ := by
      rw [integral_finsetSum _ (fun k _ => (integrable_moment hi hB k).const_mul _)]
      simp only [integral_const_mul, moment]

end HNSix.MomentTrace
