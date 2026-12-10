import Submission.E101.Stationary.KeepExtension
import Submission.E101.Stationary.KeepSource

/-!
# Fixed-marginal Borel keep-bit extension

Import `E101.Stationary.Keep`; the API is in `E101.Stationary.Keep`. Each finite
experiment chooses `k n ω : Cell → Bool` **once** in the old lab. The origin is
uniform in `rootWindow (r n)`; use `r := id`, `hr := tendsto_id` for every radius.
The output law lives on `Ω × Bits` with the product action and the original `Ω`
as factor. It need not be a deterministic thinning on `Ω`.

* `exists_extension`: a lower bound on expected count / area and a.e. finite-list
  implications in the rerooted lab. For actual finite selections see `ofFinset`,
  `measurable_ofFinset` and the samplewise identity `sum_score_ofFinset`.
* `exists_extension_of_retention`: bound the average of the source one-site keep
  probabilities. The bound holds at every site of the stationary output.
* `exists_positive_extension_of_probability`: on probability at least `p`, a
  fraction at least `d` is kept. The output score and keep probability are at
  least `p*d`; samples outside the passing event may keep nothing.
* `exists_extension_of_defect`: each list may instead have a vanishing *average*
  probability of failure. `exists_limit_component_of_defect` also returns the
  invariant stable subsequential limit and the selected component label.
* `IsExtension.projection`, `.ergodic`, `.score_pos`, `.retained` and `.good` are
  the factor, joint generator ergodicity, activity, live containment and simultaneous
  Borel tests. `.retention_ge` and `.loss_le` give probability bounds.

`Good` is tested on the whole parent base, not on a record rebuilt from its
retained cells. For a rule on every finite list use `P := id : List Cell → List Cell`.
There are no rank, field, packing or finite-support assumptions.

With `Process.EncodeBoundary`, `StableFoelner` and `ErgComponent` built, from `kernel/`:
```
./build.sh E101/Stationary/Keep{Basic,Source,Limit,Extension} E101/Stationary/Keep{,Audit}
```
-/

namespace E101.Stationary.Keep

open E101.Process MeasureTheory Filter
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] (hμ : PairErgodic (((1, 0) : Cell) +ᵥ ·) (((0, 1) : Cell) +ᵥ ·) μ)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {k : ℕ → Ω → Bits} (hk : ∀ n, Measurable (k n))
    {live : Ω → Bits} (hlive : Measurable live)
    (he : ∀ g : Cell, ∀ᵐ ω ∂μ, live (g +ᵥ ω) = shift g (live ω))
    (hsub : ∀ n, ∀ᵐ ω ∂μ, ∀ p, k n ω p = true → live ω p = true)
    {P : ι → List Cell} {Good : ι → Set Ω} (hm : ∀ i, MeasurableSet (Good i))
    (hg : ∀ i n, ∀ g ∈ rootWindow (r n), ∀ᵐ ω ∂μ,
      (∀ p ∈ P i, k n ω (g + p) = true) → g +ᵥ ω ∈ Good i)
include hμ hr hk hlive he hsub hm hg

/-- Single-crop extension: lower bound the expected number of kept cells per area, and
verify each list implication on the uniformly rerooted source. A positive `a` gives
positive output bit score by `IsExtension.score_pos`. -/
theorem exists_extension {a : ℝ} (hd : ∀ᶠ n in atTop,
    a ≤ (∫ ω, (count (rootWindow (r n)) (k n ω) : ℝ) ∂μ) / (rootWindow (r n)).card) :
    ∃ ν : ProbabilityMeasure (Ω × Bits), IsExtension μ ν live P Good a := by
  apply exists_extension_of_defect hμ hr hk hlive hm _ (tendsto_live_defect he hsub)
    (fun i => tendsto_defect_of_ae (P i) (hg i))
  simpa only [integral_density_eq_count_div] using hd

/-- Probability formulation: a lower bound on the average one-site keep probability in
large experiments is a lower bound at *each* site of the selected ergodic law. -/
theorem exists_extension_of_retention {a : ℝ} (hkeep : ∀ᶠ n in atTop,
    a ≤ (∑ g ∈ rootWindow (r n), μ.real {ω | k n ω g = true}) / (rootWindow (r n)).card) :
    ∃ ν : ProbabilityMeasure (Ω × Bits), IsExtension μ ν live P Good a ∧
      ∀ p, a ≤ (ν : Measure (Ω × Bits)).real {z | z.2 p = true} := by
  obtain ⟨ν, hν⟩ := exists_extension hμ hr hk hlive he hsub hm hg (a := a) (hkeep.mono fun n hn => by
    rw [← integral_density_eq_count_div, integral_density_eq_avg_prob _ (hk n)]; exact hn)
  exact ⟨ν, hν, hν.retention_ge_at⟩

/-- A positive probability of a positive-density choice suffices. In particular the
bound is on the unconditional law: there is no bias of the base toward passing samples. -/
theorem exists_positive_extension_of_probability {p d : ℝ} (hp : 0 < p) (hd : 0 < d)
    (hpass : ∀ᶠ n in atTop, p ≤ μ.real {ω | d ≤ density (rootWindow (r n)) (k n ω)}) :
    ∃ ν : ProbabilityMeasure (Ω × Bits), IsExtension μ ν live P Good (p*d) ∧
      0 < ∫ z, score z.2 ∂(ν : Measure (Ω × Bits)) := by
  have hcount := hpass.mono fun n hn => le_integral_density_of_prob _ (hk n) hd.le hn
  obtain ⟨ν, hν⟩ := exists_extension hμ hr hk hlive he hsub hm hg
    (by simpa only [integral_density_eq_count_div] using hcount)
  exact ⟨ν, hν, hν.score_pos (mul_pos hp hd)⟩

end E101.Stationary.Keep
