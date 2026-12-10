import Submission.E101.Stationary.CrossLimit
import Submission.E101.Stationary.CrossLocal

/-!
# Transverse whole-wire sampler

`ν : Kernel Ω (ℝ × A)` and `κ : Kernel Ω (ℝ × B)` satisfy `IsStripKernel` on
one ergodic lattice probability space. `Transverse v w` follows from separated
ports; no diffuse speed law, global bound on counts or second moment is needed.
For `ρ = stripMarkMarginal μ ν` and `σ = stripMarkMarginal μ κ` the answers are:

* **Macroscopic:** area times `(ρ.prod σ).withDensity (crossJac v w)`, where
  `crossJac v w (a,b) = ENNReal.ofReal |v a - w b|`.
  `crossing_scale` identifies the pushforward of the empirical offset product
  with `empiricalCross`, the actual crossing measure rescaled by area.
  `crossPoint_volume` and `crossing_lebesgue` compute the change of variables.
  `tendsto_crossing_window` is the deterministic product-limit calculation.
  `K.exists_crossWeak_subseq L erg hv hw sep` extracts from any diverging real
  scales, simultaneously for all bounded Lebesgue continuity windows and all
  bounded continuous tests of position and both marks. `K.tendstoInMeasure_crossWindow`
  gives full real-scale convergence in probability for each such test. These
  interfaces only need second-countable marks with measurable opens.
* **Microscopic:** `K.crossMarkMean_eq L sep erg` identifies the entire measure
  on **marks** obtained by counting ordered pairs in `[0,1)²` and averaging.
  It needs only measurable mark spaces. `K.integral_unit_crossings` is the
  real total intensity, and `K.lintegral_squareMarks` allows any nonnegative
  measurable joint marking. `K.integrable_local_crossings` proves finite first
  moment locally even for tests with all marks. `K.tendsto_crossCount` gives
  the full sequence of integer-square means in L¹ for every measurable mark set.

The rectangle proof makes the two membership bits clopen, so speed atoms
and positive mark-boundary mass are harmless. `K.ae_crossBoxMean` tiles the
actual square with half-open cells (no assertion about the mass on a grid
line). `PairErgodic.lintegral_eq_of_crossBoxLimit` compares bounded truncations
to the macro density, passes by monotone convergence, then uses full BoxMean.
There is **no microscopic Lebesgue factor** asserted inside a cell.

Build from `kernel/` after `StripWeak` and `BoxMean`:
```
./build.sh E101/Stationary/Cross{Geometry,Kernel,Jacobian,WeakTools,Weak,Cell,Rect,Tiling,Moment,Mean,Local,Limit} E101/Stationary/Cross{,Audit}
```
-/

namespace E101.Stationary
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

/-- A uniform port gap is more than enough for all the transverse interfaces. -/
theorem Transverse.of_gap {A B : Type*} {v : A → ℝ} {w : B → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ a b, δ ≤ |v a - w b|) : Transverse v w := by
  intro a b h
  simpa only [h, sub_self, abs_zero, lt_self_iff_false] using hδ.trans_le (hgap a b)

/-- For enumerated whole wires this is the actual counting measure, with one
atom per ordered pair of names, even when many pairs meet at the same point. -/
theorem crossing_sum_dirac {A B I J : Type*} [MeasurableSpace A] [MeasurableSpace B] [Countable J]
    {v : A → ℝ} {w : B → ℝ} (hv : Measurable v) (hw : Measurable w) (p : I → ℝ × A) (q : J → ℝ × B) :
    crossing v w (Measure.sum fun i => Measure.dirac (p i)) (Measure.sum fun j => Measure.dirac (q j)) =
      Measure.sum fun ij : I × J => Measure.dirac (crossMap v w (p ij.1,q ij.2)) := by
  simp only [crossing, Measure.prod_sum, Measure.dirac_prod_dirac, Measure.map_sum (measurable_crossMap hv hw).aemeasurable,
    Measure.map_dirac' (measurable_crossMap hv hw)]

end
end E101.Stationary
