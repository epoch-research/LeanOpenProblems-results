import Submission.E101.Stationary.JetSampleLimit

/-! # The actual crossing sum and the strip interface

Different representatives may have identical static codes or even identical
records. The product formula counts ordered **indices**, with multiplicity.
The whole-list weight is `1/R`, and the pair weight is its square. No random
marking, equivariance of the additional coefficients, or count normalization.
-/
namespace E101.Stationary.JetSample
open E101.Radial MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped ENNReal ProbabilityTheory BoundedContinuousFunction
noncomputable section

/-- The lab affine coefficients are already frozen (and may have been
rescaled or had a global gauge subtracted). No bounds on any field. -/
structure LabWire (A : Type*) where
  offset : ℝ
  code : A
  intercept : ℝ
  slope : ℝ

variable {A B D E : Type*}

def LabWire.entry (R : ℝ) (u : LabWire A) : Wire A Jet :=
  ((u.offset/R,u.code), labJet R u.intercept u.slope)

variable [MeasurableSpace A] [MeasurableSpace B]

def staticList (u : D → LabWire A) : Measure (ℝ × A) := Measure.sum fun i => Measure.dirac ((u i).offset,(u i).code)

def wholeList (R : ℝ) (u : D → LabWire A) : Measure (Wire A Jet) :=
  ENNReal.ofReal R⁻¹ • Measure.sum fun i => Measure.dirac ((u i).entry R)

/-- Mere attachment of the marks changes nothing in the input to `StripWeak`. -/
theorem wholeList_fst (R : ℝ) (u : D → LabWire A) : (wholeList R u).fst = empiricalOffset (staticList u) R := by
  simp only [wholeList, staticList, Measure.fst, empiricalOffset, Measure.map_smul,
    Measure.map_sum measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst,
    Measure.map_sum (measurable_offsetScale _).aemeasurable, Measure.map_dirac' (measurable_offsetScale _)]
  rfl

/-- Read at the *physical* crossing time; divide only its location by `R`. -/
def labPair (v : A → ℝ) (w : B → ℝ) (R : ℝ) (u : LabWire A) (z : LabWire B) : Observation A B Scalar Scalar :=
  let X := crossPoint (v u.code) (w z.code) u.offset z.offset
  (((X.1/R,X.2/R),u.code,z.code), finite (u.intercept + X.1*u.slope), finite (z.intercept + X.1*z.slope))

omit [MeasurableSpace A] [MeasurableSpace B] in
theorem readPair_entry (v : A → ℝ) (w : B → ℝ) {R : ℝ} (hR : R ≠ 0) (u : LabWire A) (z : LabWire B) :
    readPair (meet v w (u.entry R,z.entry R)) = labPair v w R u z := by
  let X := crossPoint (v u.code) (w z.code) u.offset z.offset
  have eq : crossPoint (v u.code) (w z.code) (u.offset/R) (z.offset/R) = (X.1/R,X.2/R) := by
    apply Prod.ext <;> dsimp [X,crossPoint,div_eq_mul_inv] <;> ring
  have t : R * (X.1 / R) = X.1 := by field_simp
  simp only [meet, LabWire.entry, readPair, crossMap, eq, eval_labJet, t]; rfl

/-- At each positive scale, equality with the actual double list, not just
with its limit. The two wires need not have met a designated row. -/
theorem sample_wholeList [Countable D] [Countable E] {v : A → ℝ} {w : B → ℝ}
    (hv : Measurable v) (hw : Measurable w) {R : ℝ} (hR : 0 < R) (u : D → LabWire A) (z : E → LabWire B) :
    sample v w (wholeList R u) (wholeList R z) = (ENNReal.ofReal R⁻¹)^2 •
      Measure.sum (fun ij : D × E => Measure.dirac (labPair v w R (u ij.1) (z ij.2))) := by
  simp only [sample, meetLaw, wholeList, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_sum, Measure.dirac_prod_dirac, Measure.map_smul, Measure.map_sum (measurable_meet hv hw).aemeasurable,
    Measure.map_dirac' (measurable_meet hv hw), Measure.map_sum measurable_readPair.aemeasurable,
    Measure.map_dirac' measurable_readPair, readPair_entry _ _ hR.ne', smul_smul, sq]

/-- Deterministic entry point when the static projection is supplied as an
`empiricalOffset`; e.g. rewrite by `wholeList_fst`. -/
theorem StaticLimit.of_empiricalOffset [TopologicalSpace A] {K : Type*} [MeasurableSpace K]
    (m : Measure (ℝ × A)) (hm : ∀ a b, m (offsetSlab a b) < ∞) (ρ : Measure A) (R : ℕ → ℝ)
    (M : ℕ → Measure (Wire A K)) (hfst : ∀ n, (M n).fst = empiricalOffset m (R n))
    (hc : ∀ (k : ℤ) (f : (ℝ × A) →ᵇ ℝ), Tendsto (fun n => ∫ x in offsetSlab k (k+1), f x ∂empiricalOffset m (R n)) atTop
      (𝓝 (∫ x in offsetSlab k (k+1), f x ∂volume.prod ρ))) : StaticLimit M ρ where
  finite n a b := by rw [hfst]; exact empiricalOffset_finite hm ..
  cell k f := by simp only [hfst]; exact hc k f

/-- Optional stationary source of the **static** input. On the good sample,
*every* lift over the actual static lists is allowed, even if chosen after
fixing the sample. The subsequent kernel extraction itself is deterministic. -/
theorem exists_staticLimit_of_strip {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K]
    [TopologicalSpace A] [SecondCountableTopology A] [OpensMeasurableSpace A]
    [AddAction (ℤ × ℤ) Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Kernel Ω (ℝ × A)} {v : A → ℝ} (S : IsStripKernel μ ν v)
    (erg : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂μ, ∀ M : ℕ → Measure (Wire A K),
      (∀ n, (M n).fst = empiricalOffset (ν x) (R (s n))) → StaticLimit M (stripMarkMarginal μ ν) := by
  obtain ⟨s,hs,h⟩ := S.exists_localWeak_subseq erg (fun k : ℤ => (k:ℝ)) (fun k => (k:ℝ)+1) hR
  refine ⟨s,hs,?_⟩
  filter_upwards [h,S.ae_locallyFinite] with x hx hf M hM
  exact StaticLimit.of_empiricalOffset _ hf _ _ M hM hx

end
end E101.Stationary.JetSample
