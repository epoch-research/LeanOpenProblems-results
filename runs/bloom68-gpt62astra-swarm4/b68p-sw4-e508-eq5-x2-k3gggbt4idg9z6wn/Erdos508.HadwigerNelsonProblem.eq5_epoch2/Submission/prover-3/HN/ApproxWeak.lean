import Submission.HN.Circle

/-! # Local weak compactness for bounded simplex-valued data

Use the positive square-integrable gauge `(1 + ‖x‖)⁻²`. Sequential Banach–Alaoglu
and the Hilbert space Riesz isomorphism give one subsequence for all inks. On a
bounded disk the reciprocal gauge is bounded, so no tests in local `L²` are lost.
-/
namespace HN.Approx
open MeasureTheory Metric Filter Set NormedSpace
open scoped Topology ENNReal RealInnerProductSpace

abbrev disk (R : ℝ) : Set Plane := closedBall 0 R

/-- Weak `L²` testing on every disk of finite radius (no continuity of the test required). -/
def WeakLocal (u : ℕ → Plane → ℝ) (v : Plane → ℝ) : Prop :=
  ∀ (R : ℝ) (g : Plane → ℝ), MemLp g 2 (volume.restrict (disk R)) →
    Tendsto (fun n ↦ ∫ x in disk R, u n x * g x) atTop (𝓝 (∫ x in disk R, v x * g x))

/-- Simultaneous weak subsequence extraction in a real separable Hilbert space. -/
theorem hilbert_subsequence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {ι : Type*} [Countable ι]
    (u : ℕ → ι → E) (B : ℝ) (hB : ∀ n i, ‖u n i‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : ι → E), StrictMono φ ∧ ∀ i (t : E),
      Tendsto (fun n ↦ ⟪u (φ n) i, t⟫) atTop (𝓝 ⟪v i, t⟫) := by
  let K : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) B
  have hc : IsCompact K := WeakDual.isCompact_closedBall 0 B
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact ℝ E K hc
  let U (n : ℕ) (i : ι) : K := ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (u n i)), by
    change dist (InnerProductSpace.toDual ℝ E (u n i)) 0 ≤ B
    simpa using hB n i⟩
  obtain ⟨a, φ, hm, ha⟩ := CompactSpace.tendsto_subseq U
  refine ⟨φ, fun i ↦ (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual (a i).val), hm, ?_⟩
  intro i t
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous t).comp continuous_subtype_val).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp ha i)

private noncomputable def weight (x : Plane) : ℝ := ((1 + ‖x‖)^2)⁻¹
private lemma weight_pos (x : Plane) : 0 < weight x := by unfold weight; positivity
private lemma weight_meas : Measurable weight := by fun_prop [weight]
private lemma weight_L2 : MemLp weight 2 volume := by
  apply (memLp_two_iff_integrable_sq weight_meas.aestronglyMeasurable).mpr
  have h := integrable_one_add_norm (E := Plane) (μ := volume) (r := 4) (by norm_num)
  have e : (fun x : Plane ↦ weight x ^ 2) = (fun x : Plane ↦ (1 + ‖x‖) ^ (-(4:ℝ))) := by
    funext x
    rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    simp [weight, inv_pow, ← pow_mul]
  rw [e]; exact h

private noncomputable abbrev H := Lp ℝ 2 (volume (α := Plane))

/-- A disk `L²` test divided by the gauge and extended by zero remains in plane `L²`. -/
private lemma reciprocal_test {R : ℝ} {g : Plane → ℝ} (hg : MemLp g 2 (volume.restrict (disk R))) :
    MemLp ((disk R).indicator fun x ↦ g x / weight x) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_closedBall]
  apply (hg.const_mul ((1 + |R|)^2)).mono
  · simp only [weight, div_inv_eq_mul]
    exact hg.1.mul (show Measurable (fun x : Plane ↦ (1 + ‖x‖)^2) by fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := disk R) measurableSet_closedBall] with x hx
  have hx' : ‖x‖ ≤ R := by simpa using hx
  have hl : (1 + ‖x‖)^2 ≤ (1 + |R|)^2 := by gcongr; exact hx'.trans (le_abs_self _)
  simp only [weight, div_inv_eq_mul, norm_mul, Real.norm_eq_abs, abs_pow, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖),
    abs_of_nonneg (by positivity : 0 ≤ 1 + |R|)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hl (abs_nonneg (g x))

/-- Sequential compactness of measurable probability vectors for simultaneous local weak `L²`
convergence. The returned representatives take values in `[0,1]` **everywhere**. -/
theorem simplex_subsequence (u : ℕ → Ink → Plane → ℝ) (hu : ∀ n i, Measurable (u n i))
    (hb : ∀ n i x, u n i x ∈ Icc 0 1) (hsum : ∀ n x, ∑ i, u n i x = 1) :
    ∃ (φ : ℕ → ℕ) (f : Ink → Plane → ℝ), StrictMono φ ∧
      (∀ i, Measurable (f i)) ∧ (∀ i x, f i x ∈ Icc 0 1) ∧
      (∀ᵐ x ∂volume, ∑ i, f i x = 1) ∧ ∀ i, WeakLocal (fun n ↦ u (φ n) i) (f i) := by
  classical
  let : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let W := weight_L2.toLp weight
  have hle (n : ℕ) (i : Ink) (x : Plane) : ‖weight x * u n i x‖ ≤ weight x := by
    rw [Real.norm_of_nonneg (mul_nonneg (weight_pos x).le (hb n i x).1)]
    exact mul_le_of_le_one_right (weight_pos x).le (hb n i x).2
  have hL n i : MemLp (fun x ↦ weight x * u n i x) 2 volume :=
    weight_L2.mono' (weight_meas.mul (hu n i)).aestronglyMeasurable (.of_forall (hle n i))
  let U (n : ℕ) (i : Ink) : H := (hL n i).toLp _
  have hU n i : (U n i : Plane → ℝ) =ᵐ[volume] fun x ↦ weight x * u n i x := (hL n i).coeFn_toLp
  have hW : (W : Plane → ℝ) =ᵐ[volume] weight := weight_L2.coeFn_toLp
  have hB n i : ‖U n i‖ ≤ ‖W‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hU n i, hW] with x hx hw
    simpa [hx, hw, Real.norm_of_nonneg (weight_pos x).le] using hle n i x
  obtain ⟨φ, V, hφ, hweak⟩ := hilbert_subsequence U ‖W‖ hB
  have hpos (i : Ink) : 0 ≤ᵐ[volume] (V i : Plane → ℝ) := by
    apply ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    · exact fun s _ h ↦ integrableOn_Lp_of_measure_ne_top (V i) (by norm_num) h.ne
    intro s hs hfin
    let t : H := indicatorConstLp 2 hs hfin.ne 1
    have hi (v : H) : ⟪v, t⟫ = ∫ x in s, v x := (real_inner_comm _ _).trans
      (L2.inner_indicatorConstLp_one hs hfin.ne v)
    rw [← hi]
    apply ge_of_tendsto (hweak i t)
    refine .of_forall fun n ↦ ?_
    rw [hi]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae (s := s) (hU (φ n) i)] with x hx
    exact hx.ge.trans' (mul_nonneg (weight_pos _).le (hb _ _ _).1)
  have hUs n : ∑ i, U n i = W := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (U n), ae_all_iff.mpr (hU n), hW] with x hx ha hz
    change ((∑ i, U n i : H) : Plane → ℝ) x = W x
    rw [hx, hz]
    simp only [Finset.sum_apply, ha, ← Finset.mul_sum, hsum, mul_one]
  have hVs : ∑ i, V i = W := by
    apply ext_inner_right ℝ
    intro t
    have hl := tendsto_finsetSum Finset.univ (fun i _ ↦ hweak i t)
    simpa only [← sum_inner, hUs] using (tendsto_nhds_unique hl
      (show Tendsto (fun n ↦ ∑ i, ⟪U (φ n) i, t⟫) atTop (𝓝 ⟪W, t⟫) by
        simpa only [← sum_inner, hUs] using (tendsto_const_nhds (x := ⟪W,t⟫) (f := atTop (α := ℕ)))))
  have haes : ∀ᵐ x ∂volume, ∑ i, V i x = weight x := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ V, hW] with x hx hw
    simpa only [hVs, hw, Finset.sum_apply] using hx.symm
  let f (i : Ink) (x : Plane) := max 0 (min 1 (V i x / weight x))
  have hf i : Measurable (f i) := measurable_const.max (measurable_const.min
    ((Lp.stronglyMeasurable (V i)).measurable.div weight_meas))
  have hrep : ∀ᵐ x ∂volume, ∀ i, f i x = V i x / weight x := by
    filter_upwards [ae_all_iff.mpr hpos, haes] with x hp hs i
    have hi : V i x ≤ weight x := hs ▸ Finset.single_le_sum (f := fun j ↦ V j x)
      (fun j _ ↦ hp j) (Finset.mem_univ i)
    simp only [f, min_eq_right ((div_le_one (weight_pos _)).mpr hi),
      max_eq_right (div_nonneg (hp i) (weight_pos _).le)]
  refine ⟨φ, f, hφ, hf, fun i x ↦ ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩, ?_, ?_⟩
  · filter_upwards [hrep, haes] with x hx hs
    simp [hx, ← Finset.sum_div, hs, (weight_pos x).ne']
  intro i R g hg
  let T := (reciprocal_test hg).toLp _
  have hT : (T : Plane → ℝ) =ᵐ[volume] (disk R).indicator (fun x ↦ g x / weight x) :=
    (reciprocal_test hg).coeFn_toLp
  have he (v : H) (a : Plane → ℝ) (hv : (v : Plane → ℝ) =ᵐ[volume] fun x ↦ weight x * a x) :
      ⟪v, T⟫ = ∫ x in disk R, a x * g x := by
    rw [L2.inner_def, ← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards [hT, hv] with x ht hx
    rw [Real.inner_apply, ht, hx]
    by_cases hd : x ∈ disk R
    · rw [indicator_of_mem hd, indicator_of_mem hd]; field_simp [(weight_pos x).ne']
    · simp [hd]
  have hV : (V i : Plane → ℝ) =ᵐ[volume] fun x ↦ weight x * f i x := by
    filter_upwards [hrep] with x hx
    rw [hx i]
    field_simp [(weight_pos x).ne']
  simpa only [he (V i) (f i) hV, fun n ↦ he (U (φ n) i) _ (hU (φ n) i)] using hweak i T

end HN.Approx
