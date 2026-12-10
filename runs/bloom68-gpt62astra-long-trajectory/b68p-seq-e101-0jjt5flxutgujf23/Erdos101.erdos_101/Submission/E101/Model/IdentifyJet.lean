import Submission.E101.Model.IdentifyBlind
import Submission.E101.Stationary.JetSampleKernel
import Submission.E101.Analysis.FitLawKernel

/-! # Recovering a finite affine jet on a typical offset line

All times on this line test one and the same jet law. Two distinct finite
Dirac evaluations determine it, even with the total convention for a blind
boundary evaluation. No moment is used to prove concentration.
-/
namespace E101.Model
open MeasureTheory Measure ProbabilityTheory Set Radial Stationary
open JetSample (Jet scalarAt)
noncomputable section

private theorem coeff_eq_of_two_evals {s t : ℝ} (ne : s ≠ t) {c d : JetSample.Coeff}
    (hs : c 0 + s*c 1 = d 0 + s*d 1) (ht : c 0 + t*c 1 = d 0 + t*d 1) : c = d := by
  have eqn : (s-t)*(c 1-d 1) = 0 := by linear_combination hs - ht
  have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left (sub_ne_zero.mpr ne))
  have h₀ : c 0 = d 0 := by rw [h₁] at hs; exact add_right_cancel hs
  apply PiLp.ext; intro i; fin_cases i <;> assumption

/-- Two distinct times suffice; one fixed time would allow both a blind
boundary jet and an undetermined finite slope. -/
theorem jet_dirac_of_two_evals {ν : Measure Jet} [IsProbabilityMeasure ν] {s t u v : ℝ} (ne : s ≠ t)
    (hs : ν.map (JetSample.eval s) = dirac (finite u)) (ht : ν.map (JetSample.eval t) = dirac (finite v)) :
    ∃ c : JetSample.Coeff, ν = dirac (finite c) := by
  have atTime {r y : ℝ} (h : ν.map (JetSample.eval r) = dirac (finite y)) :
      ∀ᵐ j ∂ν, JetSample.eval r j = finite y := by
    apply ae_of_ae_map (JetSample.measurable_eval_at r).aemeasurable (p := fun x => x = finite y)
    simp [h]
  have two : ∀ᵐ j ∂ν, ∃ c : JetSample.Coeff, j = finite c ∧ c 0+s*c 1 = u ∧ c 0+t*c 1 = v := by
    filter_upwards [atTime hs,atTime ht] with j h₁ h₂
    rcases finite_or_boundary j with ⟨c,rfl⟩ | ⟨e,rfl⟩
    · rw [JetSample.eval_finite] at h₁ h₂
      exact ⟨c,rfl,isOpenEmbedding_finite.injective h₁,isOpenEmbedding_finite.injective h₂⟩
    · have bad {r y : ℝ} (he : JetSample.eval r (boundary e) = finite y) : ¬JetSample.Good r (boundary e) := by
        intro g
        have h := (JetSample.finite_eval_iff r _ g).mp (he ▸ height_finite_pos y)
        simp at h
      exact (ne (JetSample.bad_time_unique e (bad h₁) (bad h₂))).elim
  obtain ⟨_,c,_,cs,ct⟩ := two.exists
  have eqn : id =ᵐ[ν] fun _ => finite c := by
    filter_upwards [two] with j ⟨d,hd,ds,dt⟩
    exact hd.trans (congrArg finite (coeff_eq_of_two_evals ne (ds.trans cs.symm) (dt.trans ct.symm)))
  exact ⟨c,by simpa only [Measure.map_id,Measure.map_const,measure_univ,one_smul] using Measure.map_congr eqn⟩

/-- In particular, no values of a conditional law at exceptional prescribed
times (such as times zero and one) are needed. -/
theorem jet_dirac_of_ae_evals {ν : Measure Jet} [IsProbabilityMeasure ν] {h : ℝ → ℝ}
    (laws : ∀ᵐ t : ℝ, ν.map (JetSample.eval t) = dirac (finite (h t))) : ∃ c : JetSample.Coeff, ν = dirac (finite c) := by
  obtain ⟨s,hs⟩ := laws.exists
  obtain ⟨t,ht,ne⟩ := (laws.and (volume.ae_ne s)).exists
  exact jet_dirac_of_two_evals ne.symm hs ht

variable {B : Type*} [MeasurableSpace B] {v : B → ℝ} (hv : Measurable v) (N : Kernel (ℝ × B) Jet)

/-- A total measurable representative. Its value as an expectation is used
*after* proving the offset fiber is Dirac, not as a moment condition. -/
def jetCenter (u : ℝ × B) : JetSample.Coeff := ∫ j, unscale j ∂N u

@[fun_prop] theorem measurable_jetCenter : Measurable (jetCenter N) :=
  measurable_unscale.stronglyMeasurable.integral_kernel.measurable

variable [IsMarkovKernel N]

/-- Equality of these two scalar measures is a measurable test, including
when the static mark and the plane point both vary. -/
theorem measurableSet_scalarAt_dirac {T : Type*} [MeasurableSpace T] {p : T → Plane × B} (mp : Measurable p)
    {f : T → ℝ} (mf : Measurable f) : MeasurableSet {x | scalarAt hv N (p x) = dirac (finite (f x))} :=
  FitLaw.measurableSet_eq_finiteKernel ((scalarAt hv N).comap p mp)
    (Kernel.deterministic _ (continuous_finite.measurable.comp mf))

/-- Fix a typical code *before* passing to `(H,t)` coordinates. The two
coordinates of `jetCenter` work simultaneously at a.e. time on a.e. line. -/
theorem jetCenter_on_offsets (a : B) {r : Plane → ℝ} (mr : Measurable r)
    (laws : ∀ᵐ q, scalarAt hv N (q,a) = dirac (finite (r q))) : ∀ᵐ H : ℝ,
    N (H,a) = dirac (finite (jetCenter N (H,a))) ∧ ∀ᵐ t : ℝ,
      r (t,H+v a*t) = jetCenter N (H,a) 0 + t*jetCenter N (H,a) 1 := by
  have lines := (Ridge.ae_iff_ae_lines (v a) (measurableSet_scalarAt_dirac hv N measurable_prodMk_right mr)).mp laws
  filter_upwards [lines] with H hH
  have times : ∀ᵐ t : ℝ, (N (H,a)).map (JetSample.eval t) = dirac (finite (r (t,H+v a*t))) := by
    simpa only [JetSample.scalarAt_apply,JetSample.siteOffset_on_line] using hH
  obtain ⟨c,hc⟩ := jet_dirac_of_ae_evals times
  rw [show jetCenter N (H,a) = c by simp [jetCenter,hc]]
  refine ⟨hc,?_⟩
  filter_upwards [times] with t ht
  rw [hc,Measure.map_dirac,JetSample.eval_finite,dirac_eq_dirac_iff] at ht
  exact isOpenEmbedding_finite.injective ht.symm

end
end E101.Model
