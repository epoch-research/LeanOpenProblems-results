import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! # Integrability from an eventual bound on square means of measure-preserving copies -/

open Filter Finset MeasureTheory
open scoped Topology ENNReal

namespace TruncMean12

variable {Ω : Type*} {T : ℕ → ℕ → Ω → Ω}

private noncomputable def avg (T : ℕ → ℕ → Ω → Ω) (g : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  (∑ i ∈ range n, ∑ j ∈ range n, g (T i j x)) / (n : ℝ) ^ 2

private lemma avg_mono {g h : Ω → ℝ} (hle : g ≤ h) (n : ℕ) (x : Ω) :
    avg T g n x ≤ avg T h n x :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hle (T i j x)) (sq_nonneg _)

private lemma normalize_const {n : ℕ} (hn : n ≠ 0) (c : ℝ) :
    (∑ _i ∈ range n, ∑ _j ∈ range n, c) / (n : ℝ) ^ 2 = c := by
  simp [nsmul_eq_mul, div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0))]
  ring

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {B : ℝ}

/-- For a bounded-above integrable observable, the maximum of its mean and `B` is
uniformly bounded and eventually equal to `B` almost everywhere. -/
private lemma integral_le_of_bounded_avg (hT : ∀ i j, MeasurePreserving (T i j) μ μ)
    {g : Ω → ℝ} {K : ℝ} (hg : Integrable g μ) (hK : 0 ≤ K) (hgK : ∀ x, g x ≤ K)
    (hb : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, avg T g n x ≤ B) : (∫ x, g x ∂μ) ≤ B := by
  have hi (i j : ℕ) : Integrable (fun x ↦ g (T i j x)) μ :=
    (hT i j).integrable_comp_of_integrable hg
  have hrow (n i : ℕ) := integrable_finsetSum (range n) (fun j _ ↦ hi i j)
  have hA (n : ℕ) : Integrable (avg T g n) μ :=
    (integrable_finsetSum (range n) (fun i _ ↦ hrow n i)).div_const _
  have hmap (i j : ℕ) : (∫ x, g (T i j x) ∂μ) = ∫ x, g x ∂μ := by
    rw [← integral_map (hT i j).measurable.aemeasurable, (hT i j).map_eq]
    simpa only [(hT i j).map_eq] using! hg.aestronglyMeasurable
  have hmean {n : ℕ} (hn : n ≠ 0) : (∫ x, avg T g n x ∂μ) = ∫ x, g x ∂μ := by
    simp only [avg, integral_div, integral_finsetSum _ (fun i _ ↦ hrow n i),
      integral_finsetSum _ (fun j _ ↦ hi _ j), hmap]
    exact normalize_const hn _
  have hAK (n : ℕ) (x : Ω) : avg T g n x ≤ K := by
    obtain rfl | hn := eq_or_ne n 0
    · simpa [avg] using hK
    exact (avg_mono (T := T) (h := fun _ ↦ K) hgK n x).trans_eq (normalize_const hn K)
  let U (n : ℕ) (x : Ω) := max (avg T g n x) B
  have hU (n : ℕ) : Integrable (U n) μ := (hA n).sup (integrable_const B)
  have hlim : Tendsto (fun n ↦ ∫ x, U n x ∂μ) atTop (𝓝 B) := by
    have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n ↦ U n x) atTop (𝓝 B) := by
      filter_upwards [hb] with x hx
      exact tendsto_const_nhds.congr' (hx.mono fun n hn ↦ (max_eq_right hn).symm)
    have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖U n x‖ ≤ max K |B| := by
      refine ae_of_all _ fun x ↦ abs_le.mpr ⟨?_, max_le ?_ ?_⟩
      · exact (neg_le_neg (le_max_right K |B|)).trans ((neg_abs_le B).trans (le_max_right _ _))
      · exact (hAK n x).trans (le_max_left _ _)
      · exact (le_abs_self _).trans (le_max_right _ _)
    simpa using tendsto_integral_of_dominated_convergence (f := fun _ : Ω ↦ B)
      (fun _ ↦ max K |B|) (fun n ↦ (hU n).aestronglyMeasurable) (integrable_const _) hdom hpoint
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [← hmean hn.ne']
  exact integral_mono (hA n) (hU n) (fun x ↦ le_max_left _ _)

/-- An a.e. eventual bound on the normalized square means of a nonnegative observable
both proves integrability and bounds the integral by the very same constant. -/
theorem integrable_and_integral_le_of_mean_le (hf : Measurable f) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hT : ∀ i j, MeasurePreserving (T i j) μ μ)
    (hb : ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      (∑ i ∈ range n, ∑ j ∈ range n, f (T i j x)) / (n : ℝ) ^ 2 ≤ B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  let g (k : ℕ) (x : Ω) : ℝ := min (f x) k
  have hgm (k : ℕ) : Measurable (g k) := hf.min measurable_const
  have hg0 (k : ℕ) : 0 ≤ᵐ[μ] g k := hf0.mono fun x hx ↦ le_min hx (Nat.cast_nonneg k)
  have hgi (k : ℕ) : Integrable (g k) μ := by
    apply Integrable.of_bound (hgm k).aestronglyMeasurable (k : ℝ)
    filter_upwards [hg0 k] with x hx
    exact (abs_of_nonneg hx).le.trans (min_le_right _ _)
  have htr (k : ℕ) : (∫ x, g k x ∂μ) ≤ B := by
    refine integral_le_of_bounded_avg hT (hgi k) (Nat.cast_nonneg k) (fun _ ↦ min_le_right ..) ?_
    filter_upwards [hb] with x hx
    exact hx.mono fun n hn ↦ (avg_mono (T := T) (g := g k) (h := f) (fun _ ↦ min_le_left ..) n x).trans hn
  have hL : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B := calc
    _ ≤ ∫⁻ x, ⨆ k : ℕ, ENNReal.ofReal (g k x) ∂μ := by
      apply lintegral_mono
      intro x
      obtain ⟨k, hk⟩ := exists_nat_ge (f x)
      simpa only [g, min_eq_left hk] using le_iSup (fun k ↦ ENNReal.ofReal (g k x)) k
    _ = ⨆ k : ℕ, ∫⁻ x, ENNReal.ofReal (g k x) ∂μ :=
      lintegral_iSup (fun k ↦ (hgm k).ennreal_ofReal)
        (fun i j hij x ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij)))
    _ ≤ _ := iSup_le fun k ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hgi k) (hg0 k)]
      exact ENNReal.ofReal_le_ofReal (htr k)
  have hi : Integrable f μ := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hf0).2 (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  have hB : 0 ≤ B := (integral_nonneg_of_ae (hg0 0)).trans (htr 0)
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hB).1 ((ofReal_integral_eq_lintegral_ofReal hi hf0).le.trans hL)⟩

/-- Unnormalized adapter: the caller need not handle `n = 0` or divide by `n²`. -/
theorem integrable_and_integral_le_of_sum_le (hf : Measurable f) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hT : ∀ i j, MeasurePreserving (T i j) μ μ)
    (hb : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (∑ i ∈ range n, ∑ j ∈ range n, f (T i j x)) ≤ B * n * n) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  refine integrable_and_integral_le_of_mean_le hf hf0 hT ?_
  filter_upwards [hb] with x hx
  filter_upwards [hx, eventually_gt_atTop (0 : ℕ)] with n h hn
  exact (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hn))).2 (by simpa [sq, mul_assoc] using h)

end TruncMean12
