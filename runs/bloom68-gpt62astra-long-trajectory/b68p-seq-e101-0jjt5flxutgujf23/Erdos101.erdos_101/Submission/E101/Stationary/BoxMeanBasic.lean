import Mathlib

/-!
# Orbit averages of observations

`lpOrbitMean` is the average of the pullback iterates in `Lp`. Its values are
represented by the *actual* real orbit averages `birkhoffAverage ℝ T f n`,
even when the input is specified only up to a.e. equality. These lemmas do
not require invertibility or ergodicity. At length zero the average is zero.
-/

namespace E101.Stationary

open MeasureTheory Function Filter Finset
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T S : X → X} {f g : X → ℝ}

/-- Change of variables for an a.e. strongly measurable observation; the map
need not be an embedding. -/
theorem integral_observation_comp (hS : MeasurePreserving S μ μ) (hf : AEStronglyMeasurable f μ) :
    (∫ x, f (S x) ∂μ) = ∫ x, f x ∂μ := by
  calc
    _ = ∫ x, f x ∂μ.map S := (integral_map hS.measurable.aemeasurable (by simpa only [hS.map_eq] using hf)).symm
    _ = _ := by rw [hS.map_eq]

/-- Identify a distance in `L¹` with the mean absolute difference of any
specified representatives, without selecting new representatives. -/
theorem integral_abs_sub_eq_dist {u v : Lp ℝ 1 μ} (hu : ⇑u =ᵐ[μ] f) (hv : ⇑v =ᵐ[μ] g) :
    (∫ x, |f x - g x| ∂μ) = dist u v := by
  rw [L1.dist_eq_integral_dist]
  exact integral_congr_ae <| (hu.sub hv).symm.fun_comp abs

/-- Norm convergence in `L¹` in terms of the observed, real-valued errors. -/
theorem tendsto_L1_iff_integral_abs_sub {ι : Type*} {l : Filter ι} {U : ι → Lp ℝ 1 μ}
    {F : ι → X → ℝ} {v : Lp ℝ 1 μ} (hU : ∀ i, ⇑(U i) =ᵐ[μ] F i) (hv : ⇑v =ᵐ[μ] g) :
    Tendsto U l (𝓝 v) ↔ Tendsto (fun i => ∫ x, |F i x - g x| ∂μ) l (𝓝 0) := by
  simp_rw [fun i => integral_abs_sub_eq_dist (hU i) hv]
  exact tendsto_iff_dist_tendsto_zero

theorem measurable_orbitMean (hT : Measurable T) (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffAverage ℝ T f n) := by
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ => hf.comp (hT.iterate k))

theorem integrable_orbitMean (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (n : ℕ) :
    Integrable (birkhoffAverage ℝ T f n) μ :=
  (integrable_finsetSum (range n) fun k _ => (hT.iterate k).integrable_comp_of_integrable hf).const_mul _

theorem integral_orbitMean (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) {n : ℕ}
    (hn : n ≠ 0) : (∫ x, birkhoffAverage ℝ T f n x ∂μ) = ∫ x, f x ∂μ := by
  change (∫ x, (n : ℝ)⁻¹ * ∑ k ∈ range n, f (T^[k] x) ∂μ) = _
  rw [integral_const_mul, integral_finsetSum (f := fun k x => f (T^[k] x)) _ fun k _ => (hT.iterate k).integrable_comp_of_integrable hf]
  simp [fun k => integral_observation_comp (hT.iterate k) hf.aestronglyMeasurable, hn]

variable {p : ℝ≥0∞}

/-- The same orbit average, as an operator on equivalence classes. -/
noncomputable def lpOrbitMean (hT : MeasurePreserving T μ μ) (n : ℕ) (u : Lp ℝ p μ) : Lp ℝ p μ :=
  birkhoffAverage ℝ (Lp.compMeasurePreserving T hT) id n u

theorem coeFn_lpOrbitMean (hT : MeasurePreserving T μ μ) (n : ℕ) (u : Lp ℝ p μ) :
    ⇑(lpOrbitMean hT n u) =ᵐ[μ] birkhoffAverage ℝ T u n := by
  let U := Lp.compMeasurePreserving (E := ℝ) (p := p) T hT
  have hk (k : ℕ) : ⇑(U^[k] u) =ᵐ[μ] ⇑u ∘ T^[k] := by
    rw [show U^[k] = _ from Lp.compMeasurePreserving_iterate hT k]
    exact Lp.coeFn_compMeasurePreserving u (hT.iterate k)
  refine (Lp.coeFn_smul (n : ℝ)⁻¹ (∑ k ∈ range n, U^[k] u)).trans ?_
  apply EventuallyEq.const_smul _
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.2 hk] with x hx using sum_congr rfl fun k _ => hx k

theorem coeFn_lpOrbitMean_of_ae (hT : MeasurePreserving T μ μ) (n : ℕ) {u : Lp ℝ p μ}
    (hu : ⇑u =ᵐ[μ] f) : ⇑(lpOrbitMean hT n u) =ᵐ[μ] birkhoffAverage ℝ T f n :=
  (coeFn_lpOrbitMean hT n u).trans (hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hu n)

/-- Averaging is nonexpansive, uniformly in the side length. -/
theorem dist_lpOrbitMean_le [Fact (1 ≤ p)] (hT : MeasurePreserving T μ μ) (n : ℕ) (u v : Lp ℝ p μ) :
    dist (lpOrbitMean hT n u) (lpOrbitMean hT n v) ≤ dist u v := by
  refine (dist_birkhoffAverage_birkhoffAverage_le ℝ _ id n u v).trans ?_
  simp only [id_eq, Lp.compMeasurePreserving_iterate, (Lp.isometry_compMeasurePreserving _).dist_eq,
    sum_const, card_range, nsmul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, mul_div_cancel_left₀]

/-- Commuting base maps give commuting pullbacks (pullback reverses the order). -/
theorem commute_pullback (hS : MeasurePreserving S μ μ) (hT : MeasurePreserving T μ μ)
    (hST : Function.Commute S T) : Function.Commute (Lp.compMeasurePreserving (E := ℝ) (p := p) S hS)
      (Lp.compMeasurePreserving T hT) := by
  intro u
  rw [← Lp.compMeasurePreserving_comp_apply u hT hS, ← Lp.compMeasurePreserving_comp_apply u hS hT]
  have he : T ∘ S = S ∘ T := (funext hST).symm
  simp only [he]

/-- A pullback commuting with the generator passes through its finite average. -/
theorem pullback_lpOrbitMean (hS : MeasurePreserving S μ μ) (hT : MeasurePreserving T μ μ)
    (hST : Function.Commute S T) (n : ℕ) (u : Lp ℝ p μ) :
    Lp.compMeasurePreserving S hS (lpOrbitMean hT n u) =
      lpOrbitMean hT n (Lp.compMeasurePreserving S hS u) := by
  change Lp.compMeasurePreservingₗ ℝ S hS (_ • _) = _
  rw [map_smul, birkhoffSum, map_sum]
  exact congrArg ((n : ℝ)⁻¹ • ·) (sum_congr rfl fun k _ => ((commute_pullback hS hT hST).iterate_right k) u)

end E101.Stationary
