import Submission.E101.Stationary.StripWeak

/-!
# Stationary marked offset-strip sampler

The sample space is an arbitrary measurable probability space. Ergodicity
is for the **pair** of lattice generators, not for the vertical shift.

* For a `ProbabilityTheory.Kernel Ω (ℝ × A)`, supply `K : IsStripKernel μ ν v`:
  measurable speed, `|v| ≤ 1`, a.e. push-forward by `offsetShear v g`, and
  finite unweighted bounded-strip first moments. The kernel need **not** be
  Markov, finite, or globally bounded. `K.ae_locallyFinite` has one conull
  event for all bounded height windows.
* `K.tendsto_stripIntegral w h hab` gives full real-scale L¹ convergence
  on `[a*R,b*R)` for any `StripWeight A` (signed bounded measurable).
  `K.unit_mean_eq` identifies the limiting density with the expected unit
  strip observation. `K.exists_stripIntegral_subseq` tests countably many
  labels and windows in the same sample. `tendsto_shiftStrip` below takes
  an unbundled lattice shift, as in `Process.Code`.
* `StripCounts μ` is the ENNReal interval-only entrance (e.g. weighted
  tsums). Splitting, monotonicity, vertical reindexing, and the one-step
  horizontal membership sandwich are the only geometric fields. All may
  hold a.e.; no vanishing-error, ergodic-limit or subsequence field.
  `StripCounts.horizontal_endpoints`, `.tendsto_origin`, `.tendsto_moving`,
  `.tendsto_scaled`, `.exists_subseq` give successively the width-two
  endpoint bound, vertical L¹ identification, moving and fixed macroscopic
  samplers, and pathwise extraction. `K.counts` proves the fields for a
  bounded nonnegative marking; `K.countsOfMoment` also takes unbounded
  nonnegative weights with local first moments. `stripMass_sum_dirac`
  computes the observation on an enumeration without global summability.
* `empiricalOffset m R` retains the total intensity factor `1/R`, not a
  random probability normalization. `stripLimitMeasure μ ν` is Lebesgue
  height measure times the **finite** `stripMarkMarginal μ ν`.
  `K.tendsto_empiricalOffset` and `K.exists_empiricalOffset_rect_subseq`
  do not need a topology on marks. With second-countable, measurably open
  marks, `K.exists_localWeak_subseq` gives weak convergence on a countable
  list of finite height restrictions; `K.exists_heightSupported_subseq`
  works simultaneously for all bounded continuous, height-supported tests.
  Only subsequential pathwise convergence is asserted.

From `kernel/`, with `BoxMean` built:
```
./build.sh E101/Stationary/Strip{Counts,Scale,Kernel,Marked,Local,Weak} E101/Stationary/Strip
# Optional integration/axiom audit (also needs Process.Wire).
./build.sh E101/Stationary/StripAudit
```
-/

namespace E101.Stationary
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- Unbundled action version. Neither a global action instance nor separate
measure-preservation proofs for negative translates are needed. -/
theorem PairErgodic.tendsto_shiftStrip {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℤ × ℤ → Ω → Ω}
    (h : PairErgodic (T (1,0)) (T (0,1)) μ) (hzero : ∀ x, T 0 x = x)
    (hadd : ∀ g k x, T (g+k) x = T g (T k x)) (hm : ∀ g, Measurable (T g))
    {ν : Kernel Ω (ℝ × A)} {v : A → ℝ} (hv : Measurable v) (hv₁ : ∀ z, |v z| ≤ 1)
    (he : ∀ g, ∀ᵐ x ∂μ, ν (T g x) = (ν x).map (offsetShear v g))
    (hf : ∀ a b : ℝ, (∫⁻ x, ν x (offsetSlab a b) ∂μ) < ∞) (w : StripWeight A) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun R : ℝ => ∫ x, |stripIntegral (ν x) w (a*R) (b*R) / R -
      (b-a) * (∫ z, stripIntegral (ν z) w 0 1 ∂μ)| ∂μ) atTop (𝓝 0) := by
  let _ : AddAction (ℤ × ℤ) Ω := { vadd := T, zero_vadd := hzero, add_vadd := hadd }
  let _ : MeasurableConstVAdd (ℤ × ℤ) Ω := ⟨hm⟩
  let K : IsStripKernel μ ν v := ⟨hv, hv₁, he, hf⟩
  rw [K.unit_mean_eq w]
  exact K.tendsto_stripIntegral w h hab

end E101.Stationary
