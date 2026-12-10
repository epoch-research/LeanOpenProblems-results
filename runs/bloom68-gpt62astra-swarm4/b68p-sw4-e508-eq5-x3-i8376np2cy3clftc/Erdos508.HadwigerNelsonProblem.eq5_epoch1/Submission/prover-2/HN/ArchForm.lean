import Submission.HN.Rigidity

/-! # Rotation-stationary real additive forms on the complex algebraics

No continuity, boundedness or moment hypothesis on the sample forms. The two parents
are allowed to depend on the site and scale; independence is neither assumed nor used.
-/
namespace HNFormal
open HNAudit MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Invariance of the joint coordinate law of a real additive form. -/
def ArchFormStationary (μ : Measure Ω) (L : Ω → A →+ ℝ) : Prop :=
  ∀ u : A, ‖(u:ℂ)‖ = 1 → μ.map (fun w a => L w (a*u)) = μ.map (fun w a => L w a)

/-- For the tail bound we need only the law at one unit at a time. -/
theorem ArchFormStationary.unit_law {μ : Measure Ω} {L : Ω → A →+ ℝ}
    (hi : ArchFormStationary μ L) (hm : ∀ a, Measurable fun w => L w a)
    {u : A} (hu : ‖(u:ℂ)‖ = 1) : μ.map (fun w => L w u) = μ.map (fun w => L w 1) := by
  have he := congrArg (Measure.map (fun F : A → ℝ => F 1)) (hi u hu)
  rw [Measure.map_map (measurable_pi_apply _) (measurable_pi_lambda _ fun a => hm (a*u)),
    Measure.map_map (measurable_pi_apply _) (measurable_pi_lambda _ hm)] at he
  simpa only [Function.comp_def, one_mul] using he

/-- A quantitative small-ball tail bound, uniform in the center and in both parents.
Here the disk is the actual archimedean disk in `A`. -/
theorem archForm_two_unit_bound (μ : Measure Ω) (L : Ω → A →+ ℝ)
    (hm : ∀ a, Measurable fun w => L w a) (hi : ArchFormStationary μ L)
    (x y : A) (n : ℕ) (hxy : ‖(n+1) • (x-y)‖ ≤ 2) (ε : ℝ) :
    μ {w | ε ≤ ‖L w x - L w y‖} ≤ μ {w | ε/2 ≤ ‖L w 1 / ((n:ℝ)+1)‖} +
      μ {w | ε/2 ≤ ‖L w 1 / ((n:ℝ)+1)‖} := by
  obtain ⟨u,v,hu,hv,hs⟩ := algebraic_unit_parents ((n+1) • (x-y)) hxy
  let T : Set ℝ := {r | ε/2 ≤ ‖r / ((n:ℝ)+1)‖}
  have hT : MeasurableSet T := measurableSet_le measurable_const (measurable_id.div_const _).norm
  have tail (a : A) (ha : ‖(a:ℂ)‖ = 1) :
      μ {w | ε/2 ≤ ‖L w a / ((n:ℝ)+1)‖} = μ {w | ε/2 ≤ ‖L w 1 / ((n:ℝ)+1)‖} := by
    have h := congrArg (fun ν : Measure ℝ => ν T) (hi.unit_law hm ha)
    simpa only [Measure.map_apply (hm _) hT, T, Set.preimage_ofPred_eq] using h
  let bad (a : A) : Set Ω := {w | ε/2 ≤ ‖L w a / ((n:ℝ)+1)‖}
  calc _ ≤ μ (bad u ∪ bad v) := by
            apply measure_mono
            intro w hw
            change ε ≤ ‖L w x - L w y‖ at hw
            change ε/2 ≤ _ ∨ ε/2 ≤ _
            by_contra! h
            have he : L w u/((n:ℝ)+1) + L w v/((n:ℝ)+1) = L w x - L w y := by
              rw [← add_div, ← map_add, hs, map_nsmul, nsmul_eq_mul, Nat.cast_succ, map_sub]
              field_simp
            rw [← he] at hw
            linarith [norm_add_le (L w u/((n:ℝ)+1)) (L w v/((n:ℝ)+1))]
       _ ≤ μ (bad u) + μ (bad v) := measure_union_le ..
       _ = _ := congrArg₂ (·+·) (tail u hu) (tail v hv)

/-- **Stochastic continuity.** Approaching an algebraic site in the archimedean
plane makes the real form converge in measure, even with no integrability. -/
theorem archForm_tendstoInMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (L : Ω → A →+ ℝ)
    (hm : ∀ a, Measurable fun w => L w a) (hi : ArchFormStationary μ L)
    {ι : Type*} {l : Filter ι} {b : ι → A} {z : A} (hb : Tendsto b l (𝓝 z)) :
    TendstoInMeasure μ (fun j w => L w (b j)) l (fun w => L w z) := by
  have hsmall : TendstoInMeasure μ (fun (n : ℕ) w => L w 1 / ((n:ℝ)+1)) atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => ((hm 1).div_const _).aestronglyMeasurable)
    refine .of_forall fun w => ?_
    simpa only [← mul_div_assoc, mul_one, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (L w 1)
  apply tendstoInMeasure_iff_norm.mpr; intro ε hε
  let M (n : ℕ) := μ {w | ε/2 ≤ ‖L w 1 / ((n:ℝ)+1)‖}
  have hM : Tendsto M atTop (𝓝 0) := by
    simpa only [M, sub_zero] using tendstoInMeasure_iff_norm.mp hsmall (ε/2) (half_pos hε)
  have hMM : Tendsto (fun n => M n + M n) atTop (𝓝 0) := by simpa only [zero_add] using hM.add hM
  apply ENNReal.tendsto_nhds_zero.mpr; intro δ hδ
  obtain ⟨n, hn⟩ := (hMM.eventually_le_const hδ).exists
  have hdiff : Tendsto (fun j => b j - z) l (𝓝 0) := by simpa only [sub_self] using hb.sub_const z
  have hnear : Tendsto (fun j => ‖(n+1) • (b j - z)‖) l (𝓝 0) := by
    simpa only [smul_zero,norm_zero] using (hdiff.const_smul (n+1)).norm
  filter_upwards [hnear.eventually_le_const (show (0:ℝ)<2 by norm_num)] with j hj
  exact (archForm_two_unit_bound μ L hm hi _ _ n hj ε).trans hn

/-- **O1, invariant random real additive form.** Rational-plane approximation gives
one limit pointwise; two-parent stochastic continuity gives another limit in measure.
Uniqueness and countability give the displayed simultaneous, almost sure identity. -/
theorem archForm_rigidity (μ : Measure Ω) [IsFiniteMeasure μ] (L : Ω → A →+ ℝ)
    (hm : ∀ a, Measurable fun w => L w a) (hi : ArchFormStationary μ L) :
    ∀ᵐ w ∂μ, ∀ z : A, L w z = (z:ℂ).re * L w 1 + (z:ℂ).im * L w planeI := by
  apply ae_all_iff.mpr; intro z
  obtain ⟨p,_,_,hp⟩ := Real.exists_seq_rat_strictMono_tendsto (z:ℂ).re
  obtain ⟨q,_,_,hq⟩ := Real.exists_seq_rat_strictMono_tendsto (z:ℂ).im
  let b (n : ℕ) : A := (p n : A) + (q n : A)*planeI
  have hb : Tendsto b atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => (p n : ℂ) + (q n : ℂ)*Complex.I) atTop (𝓝 (z:ℂ))
    have P := Complex.continuous_ofReal.continuousAt.tendsto.comp hp
    have Q := Complex.continuous_ofReal.continuousAt.tendsto.comp hq
    simpa only [Function.comp_def,Complex.ofReal_ratCast,Complex.re_add_im] using P.add (Q.mul_const Complex.I)
  apply tendstoInMeasure_ae_unique (archForm_tendstoInMeasure μ L hm hi hb)
  apply tendstoInMeasure_of_tendsto_ae (fun n => (hm (b n)).aestronglyMeasurable)
  refine .of_forall fun w => ?_
  have map_rat (r : ℚ) (a : A) : L w ((r:A)*a) = (r:ℝ)*L w a :=
    map_ratCast_smul (L w) A ℝ r a
  have hval (n : ℕ) : L w (b n) = (p n:ℝ)*L w 1 + (q n:ℝ)*L w planeI := by
    change L w ((p n : A) + (q n : A)*planeI) = _
    rw [map_add, ← mul_one (p n : A), map_rat, map_rat]
  simpa only [hval] using! (hp.mul_const (L w 1)).add (hq.mul_const (L w planeI))

end
end HNFormal
