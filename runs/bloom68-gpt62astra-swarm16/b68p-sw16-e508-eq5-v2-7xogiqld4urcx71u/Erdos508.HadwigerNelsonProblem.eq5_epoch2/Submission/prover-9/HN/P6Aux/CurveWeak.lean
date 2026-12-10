import Submission.HN.P6Aux.CircleEnergy
import Submission.HN.P6Aux.PolarBound

/-! Strong decay on the rescaled output cylinder for bounded profile differences. -/
noncomputable section
namespace HNCircleKernel
open MeasureTheory Filter Metric Set HNProfile HNPolarBound
open scoped ENNReal Topology Real

/-- Borel pointwise representative of a bounded color mass on a disk. -/
structure MassTest (R : ℝ) (a : ℂ → ℝ) : Prop where
  meas : Measurable a
  range : ∀ z, a z ∈ Icc 0 1
  vanishes : ∀ z, R < ‖z‖ → a z = 0

theorem MassTest.diskTest {R a} (ha : MassTest R a) : DiskTest R a :=
  ⟨ha.meas, fun z ↦ (abs_of_nonneg (ha.range z).1).trans_le (ha.range z).2, ha.vanishes⟩

theorem MassTest.unitMass {R a} (ha : MassTest R a) (μ : Measure ℂ) : UnitMass μ a :=
  ⟨ha.meas.aestronglyMeasurable, .of_forall ha.range⟩

@[fun_prop] theorem measurable_circ (ε : ℝ) {a : ℂ → ℝ} (ha : Measurable a) : Measurable (circ ε a) := by
  unfold circ
  apply Measurable.const_mul
  have h : Measurable (fun p : ℂ × ℝ ↦ a ((p.1-cis p.2)/(ε:ℂ))) := ha.comp (by fun_prop)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem DiskTest.circ_int {R a} (ha : DiskTest R a) (ε : ℝ) (q : ℂ) :
    Integrable (fun t ↦ a ((q-cis t)/(ε:ℂ))) m :=
  Integrable.of_bound ((ha.meas.comp (by fun_prop)).aestronglyMeasurable) 1 (.of_forall fun _ ↦ ha.bdd _)

theorem DiskTest.bdd_circ {R a} (ha : DiskTest R a) (ε : ℝ) (x : ℂ) :
    ‖circ ε a x‖ ≤ ‖ε⁻¹‖ * m.real univ := by
  rw [circ, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa only [one_mul] using norm_integral_le_of_norm_le_const
    (μ := m) (f := fun t ↦ a ((x-cis t)/(ε:ℂ))) (.of_forall fun _ ↦ ha.bdd _)

theorem DiskTest.circ_zero {R a} (ha : DiskTest R a) {ε : ℝ} (he : 0 < ε) {q : ℂ}
    (hq : ε*R+1 < ‖q‖) : circ ε a q = 0 := by
  simp [circ, fun t ↦ ha.vanishes _ (norm_outside he hq t)]

theorem DiskTest.int_circ_sq {R a} (ha : DiskTest R a) {ε : ℝ} (he : 0 < ε) :
    Integrable (fun q ↦ (circ ε a q)^2) := by
  have hi : Integrable (fun q ↦ (circ ε a q)^2) (disk (ε*R+1)) := by
    refine Integrable.of_bound ((measurable_circ ε ha.meas).pow_const 2).aestronglyMeasurable
      ((‖ε⁻¹‖*m.real univ)^2) (.of_forall fun q ↦ ?_)
    rw [norm_pow]; gcongr; exact ha.bdd_circ ε q
  exact IntegrableOn.integrable_of_ae_notMem_eq_zero (s := closedBall (0:ℂ) (ε*R+1)) hi
    (.of_forall fun q hq ↦ by
      rw [mem_closedBall_zero_iff, not_le] at hq; simp [ha.circ_zero he hq])

theorem MassTest.sub {R a b} (ha : MassTest R a) (hb : MassTest R b) :
    DiskTest R (fun z ↦ a z - b z) := by
  refine ⟨ha.meas.sub hb.meas, fun z ↦ ?_, fun z hz ↦ by simp [ha.vanishes z hz, hb.vanishes z hz]⟩
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(ha.range z).1, (ha.range z).2, (hb.range z).1, (hb.range z).2]

theorem circ_sub {R a b} (ha : DiskTest R a) (hb : DiskTest R b) (ε : ℝ) (q : ℂ) :
    circ ε (fun z ↦ a z-b z) q = circ ε a q-circ ε b q := by
  simp only [circ, integral_sub (ha.circ_int ε q) (hb.circ_int ε q), mul_sub]

/-- Tensor-mass limits against the varying rescaled circle-difference kernel. -/
theorem weak_circle_pair {R : ℝ} {fn gn : ℕ → ℂ → ℝ} {f g : ℂ → ℝ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝[>] 0))
    (hfn : ∀ n, UnitMass (disk R) (fn n)) (hgn : ∀ n, UnitMass (disk R) (gn n))
    (hf : UnitMass (disk R) f) (hg : UnitMass (disk R) g)
    (htf : Tests (disk R) fn f) (htg : Tests (disk R) gn g) :
    Tendsto (fun n ↦ ∫ p : ℂ × ℂ, (fn n p.1 * gn n p.2) * (e n * κ ((e n : ℂ) * (p.2-p.1)))
      ∂(disk R).prod (disk R)) atTop (𝓝 (∫ p : ℂ × ℂ, (f p.1 * g p.2) * (2 / ‖p.2-p.1‖)
        ∂(disk R).prod (disk R))) :=
  (htf.prod htg hfn hgn hf hg).varying (fun n ↦ (hfn n).prod (hgn n)) (integrable_div_norm_sub R 2)
    (fun n ↦ integrable_scaled_κ_sub R (e n)) ((tendsto_integral_abs_scaled_κ_sub R).comp he)

/-- The physical, Jacobian-scaled squared output error tends to zero for inputs merely
converging weak-* on a fixed disk. -/
theorem tendsto_circ_energy_zero {R : ℝ} {fn : ℕ → ℂ → ℝ} {f : ℂ → ℝ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝[>] 0)) (hfn : ∀ n, MassTest R (fn n))
    (hf : MassTest R f) (ht : Tests (disk R) fn f) :
    Tendsto (fun n ↦ (∫ q, (circ (e n) (fun x ↦ fn n x-f x) q)^2) / e n) atTop (𝓝 0) := by
  let C (n : ℕ) (u v : ℂ → ℝ) := ∫ p : ℂ × ℂ, (u p.1*v p.2) * (e n * κ ((e n : ℂ)*(p.2-p.1)))
    ∂(disk R).prod (disk R)
  let D := ∫ p : ℂ × ℂ, (f p.1*f p.2) * (2 / ‖p.2-p.1‖) ∂(disk R).prod (disk R)
  have hu (n) := (hfn n).unitMass (disk R)
  have hv := hf.unitMass (disk R)
  have hconst : Tests (disk R) (fun _ ↦ f) f := fun _ _ ↦ tendsto_const_nhds
  have h₁ : Tendsto (fun n ↦ C n (fn n) (fn n)) atTop (𝓝 D) := weak_circle_pair he hu hu hv hv ht ht
  have h₂ : Tendsto (fun n ↦ C n (fn n) f) atTop (𝓝 D) := weak_circle_pair he hu (fun _ ↦ hv) hv hv ht hconst
  have h₃ : Tendsto (fun n ↦ C n f (fn n)) atTop (𝓝 D) := weak_circle_pair he (fun _ ↦ hv) hu hv hv hconst ht
  have h₄ : Tendsto (fun n ↦ C n f f) atTop (𝓝 D) := weak_circle_pair he (fun _ ↦ hv) (fun _ ↦ hv) hv hv hconst hconst
  have hi (n : ℕ) {a b : ℂ → ℝ} (ha : UnitMass (disk R) a) (hb : UnitMass (disk R) b) :
      Integrable (fun p : ℂ × ℂ ↦ (a p.1 * b p.2) * (e n * κ ((e n : ℂ) * (p.2-p.1))))
        ((disk R).prod (disk R)) := (ha.prod hb).test_integrable (integrable_scaled_κ_sub R (e n))
  have lim := (((h₁.sub h₂).sub h₃).add h₄)
  simp only [sub_self, zero_sub, neg_add_cancel] at lim
  refine lim.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp he).2] with n hn
  simp_rw [pow_two, circ_energy hn ((hfn n).sub hf) ((hfn n).sub hf)]
  dsimp [C]
  erw [← integral_sub (hi n (hu n) (hu n)) (hi n (hu n) hv),
    ← integral_sub ((hi n (hu n) (hu n)).sub (hi n (hu n) hv)) (hi n hv (hu n)),
    ← integral_add (((hi n (hu n) (hu n)).sub (hi n (hu n) hv)).sub (hi n hv (hu n))) (hi n hv hv)]
  apply integral_congr_ae; exact .of_forall fun p ↦ by simp only [Pi.sub_apply]; ring

/-- A bounded weak-* profile error is strongly negligible on every bounded rescaled annulus. -/
theorem tendsto_zero_error {R L : ℝ} (hL : 0 ≤ L) {fn : ℕ → ℂ → ℝ} {f : ℂ → ℝ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝[>] 0)) (hfn : ∀ n, MassTest R (fn n))
    (hf : MassTest R f) (ht : Tests (disk R) fn f) :
    Tendsto (fun n ↦ ∫ p, |circ (e n) (fn n) (q (e n) p) - circ (e n) f (q (e n) p)|
      ∂cylinder L) atTop (𝓝 0) := by
  have hε := tendsto_nhdsWithin_iff.mp he
  have hsmall : ∀ᶠ n in atTop, e n * L ≤ 1/2 := ((hε.1.mul_const L).eventually_lt_const (show 0 * L < 1/2 by norm_num)).mono (fun _ hx ↦ hx.le)
  have h := tendsto_circ_energy_zero he hfn hf ht
  have h' := h.sqrt.const_mul (√(8*π*L))
  simp only [Real.sqrt_zero, mul_zero] at h'
  apply squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun p ↦ abs_nonneg _) _ h'
  filter_upwards [hε.2, hsmall] with n hn hs
  simp_rw [← circ_sub (hfn n).diskTest hf.diskTest]
  exact integral_abs_comp_q_le hL hn hs (measurable_circ (e n) ((hfn n).sub hf).meas)
    (((hfn n).sub hf).int_circ_sq hn)

end HNCircleKernel
