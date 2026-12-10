import Submission.E101.Field.PeriodsKeep
import Submission.E101.Field.PeriodsDesign
import Submission.E101.Field.PeriodsFan
import Submission.E101.Field.PeriodsReadings
import Submission.E101.Process.Mask

/-!
# From signed critical periods to a public-field name model

This is the post-critical handoff in `notes/model-audit-{bridge,descent}.md`.

* `Scale.ofCritical D order`: any labelled true drawing, possibly infinite,
  in a fixed countable lab enumeration. `critical_iff_scale` does not need
  the caller to choose the enumeration. `scale_of_profiles` plugs in the
  gauge endpoint on **retained** cycles. `Scale.row`, `.laws`, `.pencil_rank`
  and `.chart` give the exact public pencil coefficients and one real camera.
* `CodeGraph` uses `flagRank`, `repOf` and `Critical.ComparisonCycle`.
  `measurable_ref`, `measurable_u`, `measurable_at_label`, `measurable_roleCoeff`
  and `measurable_factor` are Borel readings in the actual lab. `old_connected_iff`,
  `shift_gain`, `shift_column`, `transport_column` and `map_nameSpan` compare
  labs: one shear and one common real factor **per parent component**, modulo
  individual public units. The choices of least roots/paths are not invariant.
* `radius_two_fan`: for spokes of length ≤ 2, input period tests through
  length 5 suffice for *all* cycles surviving on the fan.
* `Scale.span_le_interp`, `.interp_nullity_le`, `Design.crop_rank`: bound the
  public numerator span by the scalar nullity of **two interpolation rows**,
  and bound that nullity by a block design. `Scale.visible_rank` also plugs
  directly into the physical lab Gram theorem. `numerator_rank` bounds the
  joint span of the three scalar numerators, not of their quotients.
* `postCritical_thinning` takes an active drawing with algebraic periods,
  produces a positive ergodic whole-row thinning with the same base law and
  bounds the dimension on **all** used parent names. `Crop.Ranked.camera`
  is the simultaneous finite-matrix readout. This is not broadness, field
  welding, nor an assertion that a finite approximant preserves any period.

From `kernel/`, with ordinary kernel prerequisites built:
```
./build.sh E101/Field/Periods{Walk,Units,Graph,Columns,Camera,Rank,Design,Fan,Readings,Tests,Crop,Select,Keep,,Audit}
```
-/
namespace E101.Periods
open Gauge Critical Process MeasureTheory Stationary Matrix Module Submodule
noncomputable section
variable {W S : Type*}

/-- The analytic/critical input stays on the original parent; one successful
normalization on *every output row* follows, not a separate scale at each site. -/
def scale_of_profiles (D : Drawing W S) (keep : Set S) (r : W ↪ ℕ) {b : ℕ} {z : W → Vec b}
    (aff : (D.restrict keep).AffineRows z) (extendsOnOutput : ∀ w, D.Compatible w → ∃ P : QPoly b,
      (D.restrict keep).Symbols z P ∧ (D.restrict keep).Represents z P w) : Scale k₀ (D.restrict keep) :=
  Scale.ofCritical _ r fun _ hc => D.isAlgebraic_retained_period keep aff extendsOnOutput hc

/-- A single finite matrix with no `R` in its name-dimension ceiling, for
any *one* finite cropped incidence template passing the scalar design test.
There is no unit-size, time-spacing, or field-of-definition bound on the
physical columns. This also applies to inherited units via `Scale.pull`. -/
theorem crop_camera {K : Subfield ℝ} [Fintype S] [DecidableEq S] [Fintype W] (D : Drawing W S) (N : Scale K D)
    {B θ R Δ V : ℝ} (hR : 0 < R) (ht : 0 < θ) (hd : 0 < Δ) (hV : 0 ≤ V)
    (width : (Fintype.card W : ℝ) ≤ B*R) (vel : ∀ i, |D.v i| ≤ V)
    (port : ∀ p a b, a ≠ b → Δ ≤ |D.v (D.wire p a)-D.v (D.wire p b)|)
    (deg : ∀ i, θ*R ≤ ((Gram.marks D.wire i).card : ℝ))
    (pair : ∀ i j, i ≠ j → (Gram.marks D.wire i ∩ Gram.marks D.wire j).card ≤ 1) :
    ∃ m : ℕ, (m : ℝ) ≤ (B*(2*(2*V)^2)/(θ*Δ^2))^2 ∧ ∃ (q : W → Fin m → K) (A : Matrix (Fin 3) (Fin m) ℝ),
      (∀ i, A *ᵥ (fun j => (q i j : ℝ)) = N.u i • labCol D.v D.h i) ∧ ∀ p o,
        q (D.wire p (Scale.output o)) = (N.left p o : K) • q (D.wire p 0) + (N.right p o : K) • q (D.wire p 1) := by
  have := Module.Finite.span_of_finite K (Set.finite_range N.C)
  exact ⟨_,(Nat.cast_le.mpr (N.span_le_interp N.C N.laws)).trans (Design.crop_rank N hR ht hd hV width vel port deg pair),N.finite_chart⟩

/-- The period assumption in terms of the actual input name type and true
fourfolds, as returned by the critical theorem. -/
def AlgebraicPeriods {gap : ℝ} (x : Code) (V : Valid gap x) (hg : 0 < gap) : Prop :=
  ∀ {n} (c : ComparisonCycle (Rep x) n), (CodeLab.drawing V hg).CycleOn c → IsAlgebraic ℚ (c.period fun l => x.vel l)

theorem closed_parent {gap : ℝ} {x : Code} {V : Valid gap x} {hg : 0 < gap} (hc : AlgebraicPeriods x V hg) :
    ClosedIn k₀ (CodeGraph.edges (Crop.parent x)) x.vel := by
  apply CodeGraph.closed_of_critical V hg
  intro n c h; apply hc c; intro e
  obtain ⟨p,rest⟩ := h e; exact ⟨p.val,rest⟩

/-- Simultaneous pathwise data for using the finite algebraic chart after the
positive thinning. Keep the post-critical parent `x` even though the output
code `x.mask b` can have more components on its surviving sites. -/
structure Handoff (r : ℕ) {gap : ℝ} (hg : 0 < gap) (z : CodeGraph.Base) : Prop where
  valid : Valid gap z.1
  periods : AlgebraicPeriods z.1 valid hg
  ranked : Crop.Ranked k₀ r z
  kept_live (p : Cell) : z.2 p = true → z.1.live p = true

/-- End-to-end stationary handoff. Use `H.ranked.camera H.valid hg
(closed_parent H.periods)` for the finite chart of the actual output. -/
theorem postCritical_thinning {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω]
    [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
    (D : IsDrawing μ gap X) (hg : 0 < gap)
    (periods : ∀ᵐ ω ∂μ, ∀ V : Valid gap (X ω), AlgebraicPeriods (X ω) V hg) :
    ∃ r : ℕ, ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), MeasurePreserving Prod.fst (ν : Measure (Ω × Keep.Bits)) μ ∧
      IsDrawing (ν : Measure (Ω × Keep.Bits)) gap (fun z => (X z.1).mask z.2) ∧
      ∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)), Handoff r hg (X z.1,z.2) := by
  obtain ⟨r,ν,hπ,draw,score,good⟩ := Crop.exists_ranked_thinning D hg ((D.valid.and periods).mono fun _ h => closed_parent (h.2 h.1))
  refine ⟨r,ν,hπ,draw.mask measurable_snd (fun _ => .of_forall fun _ => rfl) (good.mono fun _ h => h.1) score,?_⟩
  filter_upwards [draw.valid,good,hπ.quasiMeasurePreserving.tendsto_ae periods] with z V h hc
  exact ⟨V,hc V,h.2,h.1⟩

end
end E101.Periods
