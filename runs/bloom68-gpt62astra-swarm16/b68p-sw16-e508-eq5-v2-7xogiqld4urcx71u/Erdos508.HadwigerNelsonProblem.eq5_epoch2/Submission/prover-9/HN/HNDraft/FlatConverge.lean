import Submission.HN.HNDraft.FlatReal
import Submission.HN.P6Aux.ProfileProducts

namespace HNFlat
open MeasureTheory Set Metric Filter HNProfile
open scoped Topology ENNReal
noncomputable section

variable {fn gn : ℕ → ℂ → ℝ} {f g : ℂ → ℝ}

lemma BddDisk.unitMass (hf : BddDisk f) : UnitMass Bμ f := ⟨hf.meas.aestronglyMeasurable,ae_of_all _ hf.range⟩

def cov (f g : ℂ → ℝ) : ℝ := ∫ p, rfun f p * rfun g p ∂Ωμ

theorem cov_tendsto (hfn : ∀ n, BddDisk (fn n)) (hgn : ∀ n, BddDisk (gn n))
    (hf : BddDisk f) (hg : BddDisk g) (htf : Tests Bμ fn f) (htg : Tests Bμ gn g) :
    Tendsto (fun n ↦ cov (fn n) (gn n)) atTop (𝓝 (cov f g)) := by
  simp only [cov,bilinear_real (hfn _) (hgn _),bilinear_real hf hg]
  exact htf.prod htg (fun n ↦ (hfn n).unitMass) (fun n ↦ (hgn n).unitMass) hf.unitMass hg.unitMass _ kernel_int

theorem rad_sq_int (hf : BddDisk f) (hg : BddDisk g) : Integrable (fun p ↦ (rfun f p-rfun g p)^2) Ωμ := by
  have e (p : ℝ × ℝ) : (rfun f p-rfun g p)^2 =
    (rfun f p*rfun f p - 2*(rfun f p*rfun g p)) + rfun g p*rfun g p := by ring
  simp_rw [e]
  exact ((rprod_int hf hf).sub ((rprod_int hf hg).const_mul 2)).add (rprod_int hg hg)

theorem rad_sq_eq (hf : BddDisk f) (hg : BddDisk g) :
    (∫ p, (rfun f p - rfun g p)^2 ∂Ωμ) = cov f f - 2*cov f g + cov g g := by
  have e (p : ℝ × ℝ) : (rfun f p-rfun g p)^2 =
    (rfun f p*rfun f p - 2*(rfun f p*rfun g p)) + rfun g p*rfun g p := by ring
  have A : Integrable (fun p ↦ rfun f p*rfun f p - 2*(rfun f p*rfun g p)) Ωμ :=
    (rprod_int hf hf).sub ((rprod_int hf hg).const_mul 2)
  simp_rw [e, integral_add A (rprod_int hg hg), integral_sub (rprod_int hf hf) ((rprod_int hf hg).const_mul 2),
      integral_const_mul]; rfl

theorem rad_sq_tendsto (hfn : ∀ n, BddDisk (fn n)) (hf : BddDisk f) (ht : Tests Bμ fn f) :
    Tendsto (fun n ↦ ∫ p, (rfun (fn n) p - rfun f p)^2 ∂Ωμ) atTop (𝓝 0) := by
  have hconv := cov_tendsto hfn hfn hf hf ht ht
  have hF : Tests Bμ (fun _ ↦ f) f := fun _ _ ↦ tendsto_const_nhds
  have hcross := cov_tendsto hfn (fun _ ↦ hf) hf hf ht hF
  simp only [rad_sq_eq (hfn _) hf]
  convert (hconv.sub (hcross.const_mul 2)).add_const (cov f f) using 2; ring

theorem rad_int (hf : BddDisk f) : Integrable (rfun f) Ωμ :=
  Integrable.of_bound (measurable_rfun hf.meas).aestronglyMeasurable 2 <| ae_of_all _ fun _ ↦
    (abs_of_nonneg (hf.rad_nonneg ..)).trans_le (hf.rad_le ..)

/-- On any fixed finite measure space, convergence in mean square implies
convergence in mean. This version in terms of real Bochner integrals avoids
any conversions between `ENNReal` powers and `Lp` norms. -/
theorem abs_tendsto_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {d : ℕ → X → ℝ} (hint : ∀ n, Integrable (d n) μ) (hint₂ : ∀ n, Integrable (fun x ↦ (d n x)^2) μ)
    (hs : Tendsto (fun n ↦ ∫ x, (d n x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, |d n x| ∂μ) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := μ.real univ
  have hM : 0 < M+1 := by have := @measureReal_nonneg X _ μ univ; linarith
  let u := ε/(2*(M+1))
  have hu : 0 < u := by dsimp [u]; positivity
  have huM : u * (M+1) = ε/2 := by dsimp [u]; field_simp
  filter_upwards [hs.eventually_lt_const (sq_pos_of_pos hu)] with n hn
  have aux : u*(∫ x, |d n x| ∂μ) ≤ (∫ x, (d n x)^2 ∂μ) + (u^2)*M := by
    calc _ = ∫ x, u*|d n x| ∂μ := (integral_const_mul ..).symm
         _ ≤ ∫ x, (d n x)^2 + u^2 ∂μ :=
          integral_mono ((hint n).abs.const_mul u) ((hint₂ n).add (integrable_const _))
            (fun x ↦ by nlinarith [sq_nonneg (|d n x| - u), sq_abs (d n x), sq_nonneg u])
         _ = _ := by rw [integral_add (hint₂ n) (integrable_const _),integral_const]; simp [M,smul_eq_mul,mul_comm]
  have : u*(∫ x, |d n x| ∂μ) < u*(ε/2) := by rw [←huM]; nlinarith
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ ↦ abs_nonneg _))] using
    ((lt_of_mul_lt_mul_left this hu.le).trans (half_lt_self hε))

theorem rad_L1 (hfn : ∀ n, BddDisk (fn n)) (hf : BddDisk f) (ht : Tests Bμ fn f) :
    Tendsto (fun n ↦ ∫ p, |rfun (fn n) p - rfun f p| ∂Ωμ) atTop (𝓝 0) :=
  abs_tendsto_of_sq (fun n ↦ (rad_int (hfn n)).sub (rad_int hf)) (fun n ↦ rad_sq_int (hfn n) hf)
    (rad_sq_tendsto hfn hf ht)

def score (f g : ℂ → ℝ) (t : ℝ) := ∫ r, rad f t r * rad g t r ∂Jμ

theorem score_sym (f g : ℂ → ℝ) : score f g = score g f := by funext t; simp [score,mul_comm]

theorem score_full (hf : BddDisk f) (g : ℂ → ℝ) (t : ℝ) :
    score f g t = ∫ r, rad f t r * rad g t r := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun r hr ↦ by rw [hf.rad_zero t r hr, zero_mul])

@[fun_prop] lemma measurable_score (hf : Measurable f) (hg : Measurable g) : Measurable (score f g) := by
  unfold score; exact (StronglyMeasurable.integral_prod_right (by fun_prop)).measurable

lemma score_int (hf : BddDisk f) (hg : BddDisk g) : Integrable (score f g) ang :=
  (rprod_int hf hg).integral_prod_left

private lemma slice_prod_int (hf : BddDisk f) (hg : BddDisk g) (t : ℝ) :
    Integrable (fun r ↦ rad f t r * rad g t r) Jμ := by
  have mf := hf.meas; have mg := hg.meas
  apply Integrable.of_bound (by fun_prop) 4
  apply ae_of_all; intro r
  change |rad f _ _ * rad g _ _| ≤ 4
  rw [abs_of_nonneg (mul_nonneg (hf.rad_nonneg ..) (hg.rad_nonneg ..))]
  exact (mul_le_mul (hf.rad_le ..) (hg.rad_le ..) (hg.rad_nonneg ..) (by norm_num)).trans (by norm_num)

lemma score_est {f' g' : ℂ → ℝ} (h1 : BddDisk f) (h2 : BddDisk g) (h3 : BddDisk f') (h4 : BddDisk g') :
    (∫ t, |score f g t - score f' g' t| ∂ang) ≤
       2 * (∫ p, |rfun f p - rfun f' p| ∂Ωμ) + 2 * (∫ p, |rfun g p - rfun g' p| ∂Ωμ) := by
  let d (p : ℝ × ℝ) := rfun f p * rfun g p - rfun f' p * rfun g' p
  have hint : Integrable d Ωμ := (rprod_int h1 h2).sub (rprod_int h3 h4)
  have ha : Integrable (fun p ↦ rfun f p - rfun f' p) Ωμ := (rad_int h1).sub (rad_int h3)
  have hb : Integrable (fun p ↦ rfun g p - rfun g' p) Ωμ := (rad_int h2).sub (rad_int h4)
  calc _ ≤ ∫ t, ∫ r, |d (t,r)| ∂Jμ ∂ang := by
          apply integral_mono ((score_int h1 h2).sub (score_int h3 h4)).abs hint.abs.integral_prod_left
          intro t
          change |score f g t - score f' g' t| ≤ _
          rw [score,score,← integral_sub (slice_prod_int h1 h2 t) (slice_prod_int h3 h4 t)]
          exact abs_integral_le_integral_abs
       _ = ∫ p, |d p| ∂Ωμ := (integral_prod _ hint.abs).symm
       _ ≤ ∫ p, 2*|rfun f p-rfun f' p| + 2*|rfun g p-rfun g' p| ∂Ωμ := by
          apply integral_mono hint.abs ((ha.abs.const_mul 2).add (hb.abs.const_mul 2))
          intro p
          change |rfun f p * rfun g p - rfun f' p * rfun g' p| ≤ _
          have hA : |rfun g p| ≤ 2 := (abs_of_nonneg (h2.rad_nonneg ..)).trans_le (h2.rad_le ..)
          have hB : |rfun f' p| ≤ 2 := (abs_of_nonneg (h3.rad_nonneg ..)).trans_le (h3.rad_le ..)
          calc _ = |(rfun f p-rfun f' p)*rfun g p + rfun f' p*(rfun g p-rfun g' p)| := by ring_nf
               _ ≤ _ := abs_add_le ..
               _ ≤ _ := by simp only [abs_mul]; dsimp; nlinarith [mul_le_mul_of_nonneg_left hA
                                     (abs_nonneg (rfun f p - rfun f' p)),mul_le_mul_of_nonneg_right hB
                                     (abs_nonneg (rfun g p-rfun g' p))]
       _ = _ := by rw [integral_add (ha.abs.const_mul 2) (hb.abs.const_mul 2)]; simp [integral_const_mul]

/-- The pair-contact scores converge strongly in `L¹`, hence in measure on
the angle circle. This is the continuity input for the mesh theorem. -/
theorem score_inMeasure (hfn : ∀ n, BddDisk (fn n)) (hgn : ∀ n, BddDisk (gn n))
    (hf : BddDisk f) (hg : BddDisk g) (htf : Tests Bμ fn f) (htg : Tests Bμ gn g) :
    TendstoInMeasure ang (fun n ↦ score (fn n) (gn n)) atTop (score f g) := by
  have hb := ((rad_L1 hfn hf htf).const_mul 2).add ((rad_L1 hgn hg htg).const_mul 2)
  have hlim : Tendsto (fun n ↦ ∫ t, |score (fn n) (gn n) t - score f g t| ∂ang) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ score_est (hfn n) (hgn n) hf hg)
      (by simpa only [mul_zero,add_zero] using hb)
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    (fun n ↦ (score_int (hfn n) (hgn n)).1) (score_int hf hg).1
  have hi (n : ℕ) := (score_int (hfn n) (hgn n)).sub (score_int hf hg)
  have ee (n) : eLpNorm (score (fn n) (gn n) - score f g) 1 ang =
      ENNReal.ofReal (∫ t, |score (fn n) (gn n) t - score f g t| ∂ang) := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact (ofReal_integral_norm_eq_lintegral_enorm (hi n)).symm
  simp_rw [ee]
  simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim

end
end HNFlat
