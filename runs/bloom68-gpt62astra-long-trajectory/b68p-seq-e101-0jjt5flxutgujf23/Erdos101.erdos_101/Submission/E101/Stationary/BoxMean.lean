import Submission.E101.Stationary.BoxMeanLattice
import Submission.E101.Stationary.BoxMeanSubseq

/-!
# Mean ergodic observations of stationary lattice laws

The input is a probability law and `h : PairErgodic t y μ`. Neither axis is
assumed ergodic. There are no topological or standard Borel assumptions on
the sample space, and a real observation needs only `Integrable f μ`.

* `h.tendsto_boxMean`, `h.tendsto_squareMean` take two commuting generators.
  `h.tendsto_boxMean_translated` allows any measure-preserving rerootings.
* `h.tendsto_latticeBoxMean`, `h.tendsto_centeredBoxMean` and
  `h.tendsto_rationalBoxMean` use a measurable `ℤ × ℤ` action. Use
  `h.tendsto_shiftBoxMean` for an unbundled action. The quantities averaged
  are actual orbit evaluations (`boxMean_eq_sum`, `latticeBoxMean_eq_sum`).
* `exists_orbitMean_limit` gives a measurable, invariant one-axis limit with
  the original integral. `h.verticalLimit_ae_eq_of_shift` identifies it
  after a vanishing L¹ shift error; `h.tendsto_verticalMean_of_endpoints`
  takes an a.e. two-endpoint estimate with an integrable envelope.
* For countably many observations use `h.exists_latticeBoxMean_subseq` below,
  or `exists_subseq_ae_all_of_integral_abs` for a mixture of box/strip tests.
  Pathwise convergence is asserted **only along the common subsequence**.

With `ErgComponent` built (and `Process.Code` for the audit), from `kernel/`:
```
./build.sh E101/Stationary/BoxMean{Basic,Direction,Rect,Lattice,Subseq} E101/Stationary/BoxMean{,Audit}
```
-/

namespace E101.Stationary
open MeasureTheory Filter
open scoped Topology

/-- A single deterministic subsequence, pathwise for all tests and box
families in a countable list. Each test can have its own moving starts and
diverging side lengths. No uniform integrability across the list is needed. -/
theorem PairErgodic.exists_latticeBoxMean_subseq {X ι : Type*} [MeasurableSpace X] [Countable ι]
    [AddAction (ℤ × ℤ) X] [MeasurableConstVAdd (ℤ × ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h : PairErgodic (((1, 0) : ℤ × ℤ) +ᵥ ·) (((0, 1) : ℤ × ℤ) +ᵥ ·) μ)
    {f : ι → X → ℝ} (hf : ∀ i, Integrable (f i) μ) (s : ι → ℕ → ℤ × ℤ) {w d : ι → ℕ → ℕ}
    (hw : ∀ i, Tendsto (w i) atTop atTop) (hd : ∀ i, Tendsto (d i) atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun n => latticeBoxMean (f i) (s i (k n)) (w i (k n)) (d i (k n)) x) atTop (𝓝 (∫ z, f i z ∂μ)) :=
  exists_subseq_ae_countable_of_integral_abs
    (F := fun i n => latticeBoxMean (f i) (s i n) (w i n) (d i n)) (g := fun i _ => ∫ z, f i z ∂μ)
    (fun i n => h.toPairInvariant.integrable_latticeBoxMean (hf i) (s i n) (w i n) (d i n)) (fun _ => integrable_const _)
    (fun i => h.tendsto_latticeBoxMean (hf i) (s i) (hw i) (hd i))

end E101.Stationary
