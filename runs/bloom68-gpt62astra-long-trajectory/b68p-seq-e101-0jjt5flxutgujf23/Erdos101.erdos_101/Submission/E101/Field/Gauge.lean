import Submission.E101.Field.GaugeCode
import Submission.E101.Field.GaugeFit

/-!
# Algebraic handoff for named fourfold profiles

Entry point for §2 of `notes/model-audit-bridge.md` (no thinning/majority-fit
selection theorem). All declarations below these imports are in `E101.Gauge`.

* `QPoly.mvEquiv`, `eval_toMv`, `eval_ofMv`: ordinary bivariate total degree
  ≤ 2 in the six-vector chart. `translate` and `dilate` pull back the argument.
* `QPoly.affine_on_wire`, `Drawing.profileCompatible`: full affine profiles
  from a universal directional symbol. `generators_space` and
  `measurableSet_profile_membership` describe the actual linear gauge image.
* `Drawing.factor_at_mark`, `siteL_eq_of_same_wire`, `edgeLog_eq`: the cubic
  and the wire potential. In particular the second factor is a *wire*
  covector even when the two marks have different row witnesses.
* `Drawing.isAlgebraic_retained_period`, `CodeLab.isAlgebraic_period`: all
  motions are tested on the **parent** and represented only on retained
  wires. Conclusions concern only finite **retained** comparison cycles.
* `exists_qpoly_on_support`: fixed typical code ridge tests of a `RowLaw`
  supply one polynomial on the macro plane, with symbol on the code supports.

From `kernel/` with the existing non-Gauge prerequisites built:
```
./build.sh E101/Field/Gauge{Poly,Mv,Space,Row,Drawing,Period,Code,Ridge,Fit,,Audit}
```
-/

namespace E101.Gauge
open MeasureTheory
noncomputable section

/-- Connect the law-level conclusion to a pathwise drawing carried by those
supports. The *representative* yields a motion on every used wire; plane-a.e.
equality does **not** license restricting the original `F` to a specified
exceptional line. Nor does this assert that the motion extends off the drawing. -/
theorem exists_gauge_on_drawing_of_rowLaw {W T R : Type*} {b : ℕ} {A : Fin 4 → Type*}
    [MeasurableSpace R] [∀ i, MeasurableSpace (A i)] (S : FitLaw.RowLaw R A b)
    (ms : ∀ i, Measurable (S.speed i)) {F : Plane → Vec b}
    (ridge : ∀ i, ∀ᵐ a ∂S.μ i, HasRidge F (S.speed i a) (S.feature i a))
    (D : Drawing W T) (z : W → Vec b) (used : D.usedCodes z ⊆ codeSupport S) (aff : D.AffineRows z) :
    ∃ P : QPoly b, F =ᵐ[volume] P.eval ∧ D.Symbols z P ∧
      D.Represents z P (profileMap D.h D.v z P) ∧ D.Compatible (profileMap D.h D.v z P) := by
  obtain ⟨P,hP,rep⟩ := exists_qpoly_on_support S ms ridge
  have sym := D.symbols_of_mem used hP
  exact ⟨P,rep,sym,(D.represents_iff sym _).2 fun _ _ _ => rfl,D.profileCompatible aff sym⟩

end
end E101.Gauge
