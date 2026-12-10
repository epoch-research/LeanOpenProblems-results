import Submission.HN.ParentsIRS

/-! # A coordinate model of the rational span

For additive subgroups of the plane of complex algebraics, an element belongs to the
rational span iff some positive integral multiple belongs to the subgroup. This gives
a uniform Borel test on the membership space `Set A` (the product `A → Prop`).
-/
namespace HNFormal
open HNAudit MeasureTheory Set
noncomputable section

instance countablePlane : Countable A := by
  have h : ((A : Set ℂ)).Countable := by
    convert Algebraic.countable ℚ ℂ using 1
    ext z
    exact mem_algebraicClosure_iff
  exact h.to_subtype

/-- Coordinate test also defined on sets which are not groups. -/
def spanTest (G : Set A) (x : A) : Prop := ∃ n : ℕ, 0 < n ∧ (n:A)*x ∈ G

/-- Positive-integer saturation, presented as a rational subspace. -/
def ratHull (H : AddSubgroup A) : Submodule ℚ A where
  carrier := {x | spanTest (H : Set A) x}
  zero_mem' := ⟨1, by decide, by simp⟩
  add_mem' := by
    rintro x y ⟨n,hn,hx⟩ ⟨m,hm,hy⟩
    refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
    change ((n * m : ℕ) : A) * (x+y) ∈ H
    have h := H.add_mem (H.nsmul_mem hx m) (H.nsmul_mem hy n)
    simp only [nsmul_eq_mul] at h
    convert h using 1; push_cast; ring
  smul_mem' := by
    rintro q x ⟨n,hn,hx⟩
    refine ⟨q.den*n,Nat.mul_pos q.den_pos hn,?_⟩
    change ((q.den * n : ℕ) : A) * (q • x) ∈ H
    have h := H.zsmul_mem hx q.num
    simp only [zsmul_eq_mul] at h
    convert h using 1
    push_cast
    rw [Rat.smul_def, Rat.cast_def]
    field_simp [show (q.den : A) ≠ 0 by exact_mod_cast q.den_nz]

@[simp] theorem mem_ratHull (H : AddSubgroup A) (x : A) :
    x ∈ ratHull H ↔ spanTest (H : Set A) x := Iff.rfl

theorem subset_ratHull (H : AddSubgroup A) : (H : Set A) ⊆ ratHull H :=
  fun x hx => ⟨1, by decide, by simpa using hx⟩

/-- This is the actual `ℚ`-linear span, not just an equivariant hull. -/
theorem ratHull_eq_span (H : AddSubgroup A) : ratHull H = Submodule.span ℚ (H : Set A) := by
  apply le_antisymm _ (Submodule.span_le.mpr (subset_ratHull H))
  rintro x ⟨n,hn,hx⟩
  have h := (Submodule.span ℚ (H : Set A)).smul_mem ((n : ℚ)⁻¹) (Submodule.subset_span hx)
  convert h using 1
  rw [Rat.smul_def]
  push_cast
  field_simp [show (n:A) ≠ 0 by exact_mod_cast hn.ne']

/-- A uniform Borel coordinate test on the membership product. -/
theorem measurable_spanTest (x : A) : Measurable fun G : Set A => spanTest G x :=
  Measurable.exists fun n : ℕ => measurable_const.and (measurable_set_mem ((n:A)*x))

/-- Pulling back membership by a rotation pulls back entire rational spans, pointwise. -/
theorem spanTest_pull (G : Set A) (u x : A) :
    spanTest {z | u*z ∈ G} x ↔ spanTest G (u*x) := by
  simp only [spanTest, mem_ofPred_eq, mul_left_comm u]

/-- Rotation invariance of the **joint membership law**, on the product measurable
space `Set A = (A → Prop)`. We use preimages by multiplication, equivalently inverse
rotations. This is stronger than invariance of one-point marginals. -/
def RotationInvariant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → AddSubgroup A) : Prop :=
  ∀ u : A, ‖(u:ℂ)‖ = 1 →
    μ.map (fun ω => {x : A | u*x ∈ H ω}) = μ.map (fun ω => (H ω : Set A))

/-- Usable event form of invariance for an arbitrary measurable membership test. -/
theorem RotationInvariant.test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Ω → AddSubgroup A} (hinv : RotationInvariant μ H)
    (hm : ∀ x : A, MeasurableSet {ω | x ∈ H ω}) (u : A) (hu : ‖(u:ℂ)‖ = 1)
    (T : Set (Set A)) (hT : MeasurableSet T) :
    μ {ω | {x : A | u*x ∈ H ω} ∈ T} = μ {ω | (H ω : Set A) ∈ T} := by
  have h₁ : Measurable fun ω => {x : A | u*x ∈ H ω} :=
    measurable_set_iff.mpr fun x => measurableSet_setOfPred.mp (hm (u*x))
  have h₂ : Measurable fun ω => (H ω : Set A) :=
    measurable_set_iff.mpr fun x => measurableSet_setOfPred.mp (hm x)
  exact (Measure.map_apply h₁ hT).symm.trans ((congrArg (fun ν : Measure (Set A) => ν T) (hinv u hu)).trans (Measure.map_apply h₂ hT))

end
end HNFormal
