import Submission.E101.Process.MarkedPorts
import Submission.E101.Process.MarkedRowLaw

/-!
# From an ergodic named drawing to a static row law

In `E101.Process`, take `D : IsDrawing μ gap X` and `M : StaticMarks μ X A`.
The base `Ω` need not be the code space. The lattice-action measurability and
probability instances are needed for the ergodic sampler, not for constructing
the kernels.

* `M.kernel D i` is the counting kernel on intercept × mark of the used role-`i`
  names. `M.kernel_apply`, `M.stripMass_kernel`, `M.isStripKernel D i` and
  `M.tendsto_wireStrip` connect both the concrete `Wire` sampler and `Stationary.Strip`.
* `σ = rowMeasure μ X` restricts `μ` to `liveEvent X 0`. The four `M.code i`
  are the actual readings there. `ρ i = M.rho D i` is the **unnormalized**
  strip mean; `M.rho_mass D i` and the instances give finiteness and nonvanishing.
  `M.single_ac D i` proves `ρ i ≪ σ.map (M.code i)`; `M.code_ac_rho D i`
  proves the converse. `M.rho_apply_bin` works for every integer height bin.
* For `h : i ≠ j`, `M.pair_le_crossIntensity D i j h` bounds the designated
  pair law by the Jacobian-weighted product, with constant **one**.
  `M.pair_ac D i j h` drops the Jacobian. The physical receiving square is
  determined by flooring the stored position, even when a code offset equals 1.
* `M.rowLaw D F mF span aff` is the `E101.FitLaw.RowLaw` client for already
  spanning features. `M.reducedRowLaw D F mF aff` performs the joint essential
  span reduction itself. `aff : M.AffineOnRows F` concerns only live root rows
  and their physical velocities; it does not impose an identity on a product law.
* Starting without mark carriers, `obtain ⟨P,D'⟩ := D.exists_speedPorts hgap`
  selects a fixed rational port tuple and a whole-row mask of positive intensity.
  `P.retainedMarks D'` supplies the speed-only marks on `P.retain ∘ X`.
  `P.Carrier i` is a compact standard Borel interval with a default; use
  `StaticMarks.withPayload` for additional name-consistent readings and
  `StaticMarks.mask` to keep marks under subsequent whole-row thinning.
  `M.padded D` fills dead cells with defaults and has shift covariance on
  **all** cells without changing any counting kernel.

Build in `kernel/` (prerequisites `Process.Mask`, `Stationary.Cross` and
`Analysis.FitLawDirac`):
```
./build.sh E101/Process/Marked{Kernel,Marginal,Pairs,RowLaw,Ports,} E101/Process/MarkedAudit
```
-/
