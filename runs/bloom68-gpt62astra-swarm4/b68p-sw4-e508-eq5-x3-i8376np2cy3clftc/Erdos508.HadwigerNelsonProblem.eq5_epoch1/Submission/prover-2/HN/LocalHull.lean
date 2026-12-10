import Submission.HN.PlaneOrbit
import Submission.HN.OrbitLaw
import Submission.HN.Hull

/-! # The restricted rational-span law on each number field -/
namespace HNFormal
open HNAudit MeasureTheory Set Filter
noncomputable section

/-- Restrict the random rational span to the number field `E`. -/
def localHull (E : IntermediateField ℚ A) (H : AddSubgroup A) : Submodule ℚ E :=
  (ratHull H).comap E.val.toLinearMap

/-- A test on the full membership product for any prescribed subspace in `E`. -/
def fiberTest (E : IntermediateField ℚ A) (S : Submodule ℚ E) : Set (Set A) :=
  {G | ∀ x : E, spanTest G (x:A) ↔ x ∈ S}

theorem measurableSet_fiberTest (E : IntermediateField ℚ A) (S : Submodule ℚ E) :
    MeasurableSet (fiberTest E S) :=
  (Measurable.forall fun x : E => (measurable_spanTest (x:A)).iff (measurable_const (a := x ∈ S))).setOf

theorem mem_fiberTest (E : IntermediateField ℚ A) (S : Submodule ℚ E) (H : AddSubgroup A) :
    (H : Set A) ∈ fiberTest E S ↔ localHull E H = S := by rw [Submodule.ext_iff]; rfl

theorem mem_fiberTest_pull (E : IntermediateField ℚ A) (S : Submodule ℚ E) (H : AddSubgroup A)
    (u : E) : {x : A | (u:A)*x ∈ H} ∈ fiberTest E S ↔ pull u (localHull E H) = S := by
  rw [Submodule.ext_iff]
  apply forall_congr'
  intro x
  exact iff_congr (spanTest_pull (H : Set A) (u:A) (x:A)) Iff.rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : Ω → AddSubgroup A}

/-- All atoms of the law of `span_ℚ H ∩ E` are measurable. -/
theorem measurableSet_localHull (hm : ∀ z : A, MeasurableSet {ω | z ∈ H ω})
    (E : IntermediateField ℚ A) (S : Submodule ℚ E) : MeasurableSet {ω | localHull E (H ω) = S} := by
  simp_rw [← mem_fiberTest]
  exact (measurable_set_iff.mpr fun z => measurableSet_setOfPred.mp (hm z)) (measurableSet_fiberTest E S)

/-- Full joint rotation invariance gives equal masses for every translate of an atom;
no independence of membership coordinates is assumed. -/
theorem localHull_mass_pull (hinv : RotationInvariant μ H)
    (hm : ∀ z : A, MeasurableSet {ω | z ∈ H ω})
    (E : IntermediateField ℚ A) (u : E) (hu : ‖complexEmb E u‖ = 1) (S : Submodule ℚ E) :
    μ {ω | localHull E (H ω) = pull u S} = μ {ω | localHull E (H ω) = S} := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h := hinv.test hm (u:A) hu (fiberTest E (pull u S)) (measurableSet_fiberTest ..)
  simpa only [mem_fiberTest_pull, mem_fiberTest, (pull_injective u hu0).eq_iff] using h.symm

/-- Almost surely the rational slice in a prescribed number field has finite orbit
under **all** its norm-one multipliers. -/
theorem ae_finite_local_orbit [IsFiniteMeasure μ] (hinv : RotationInvariant μ H)
    (hm : ∀ z : A, MeasurableSet {ω | z ∈ H ω})
    (E : IntermediateField ℚ A) [FiniteDimensional ℚ E] :
    ∀ᵐ ω ∂μ, (range fun u : {u : E // ‖complexEmb E u‖ = 1} => pull u.val (localHull E (H ω))).Finite := by
  have : Countable (Submodule ℚ E) := countable_subspaces E
  exact ae_finite_orbit μ _ (measurableSet_localHull hm E) _
    (fun u S => localHull_mass_pull hinv hm E u.val u.property S)

/-- Almost surely a prescribed nonreal algebraic multiplier preserves rational-span
membership of a prescribed input point. -/
theorem ae_nonreal_mul_mem [IsFiniteMeasure μ] (hinv : RotationInvariant μ H)
    (hm : ∀ z : A, MeasurableSet {ω | z ∈ H ω})
    (b x : A) (hb : (b:ℂ).im ≠ 0) :
    ∀ᵐ ω ∂μ, x ∈ ratHull (H ω) → b*x ∈ ratHull (H ω) := by
  classical
  let t : Finset A := {x,b,planeConj b}
  obtain ⟨E,hE,ht⟩ := finite_field_containing t
  let a' : E := ⟨planeConj b, ht (by simp [t])⟩
  let b' : E := ⟨b, ht (by simp [t])⟩
  let x' : E := ⟨x, ht (by simp [t])⟩
  obtain ⟨u,hu,hd⟩ := nonreal_rotation_family (complexEmb E) a' b' rfl hb
  filter_upwards [ae_finite_local_orbit hinv hm E] with ω hω hx
  have hf : (range fun n => pull (u n) (localHull E (H ω))).Finite := by
    apply hω.subset
    rintro _ ⟨n,rfl⟩
    exact ⟨⟨u n,hu n⟩,rfl⟩
  exact (mem_multiplierField.mp (hd _ hf)) x' hx

end
end HNFormal
