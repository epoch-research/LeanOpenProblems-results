import Submission.HN.LocalHull

/-! # O1: rotation-invariant random additive subgroups of the complex algebraics

Main result: `HNFormal.subgroup_rigidity`. The law is only required to be invariant
as a law on membership coordinates, not under any given action on the sample space.
We treat finite measures, including the zero measure. -/
namespace HNFormal
open HNAudit MeasureTheory Set Filter
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {H : Ω → AddSubgroup A}

/-- Real multipliers are differences of nonreal multipliers (`b+i` and `i`). -/
theorem ae_mul_mem (hinv : RotationInvariant μ H)
    (hm : ∀ z : A, MeasurableSet {ω | z ∈ H ω}) (b x : A) :
    ∀ᵐ ω ∂μ, x ∈ ratHull (H ω) → b*x ∈ ratHull (H ω) := by
  by_cases hb : (b:ℂ).im = 0
  · have h₁ : (((b+planeI : A):ℂ)).im ≠ 0 := by change ((b:ℂ)+Complex.I).im ≠ 0; simp [hb]
    have h₂ : ((planeI:A):ℂ).im ≠ 0 := one_ne_zero
    filter_upwards [ae_nonreal_mul_mem hinv hm (b+planeI) x h₁,
      ae_nonreal_mul_mem hinv hm planeI x h₂] with ω h₁' h₂' hx
    simpa only [add_mul, add_sub_cancel_right] using (ratHull (H ω)).sub_mem (h₁' hx) (h₂' hx)
  · exact ae_nonreal_mul_mem hinv hm b x hb

/-- The first dichotomy: the rational span itself is zero or full almost surely. -/
theorem ae_ratHull_bot_or_top (hinv : RotationInvariant μ H)
    (hm : ∀ z : A, MeasurableSet {ω | z ∈ H ω}) :
    ∀ᵐ ω ∂μ, ratHull (H ω) = ⊥ ∨ ratHull (H ω) = ⊤ := by
  have hall : ∀ᵐ ω ∂μ, ∀ b x : A, x ∈ ratHull (H ω) → b*x ∈ ratHull (H ω) :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr (ae_mul_mem hinv hm b)
  filter_upwards [hall] with ω hω
  by_cases h : ratHull (H ω) = ⊥
  · exact Or.inl h
  · obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact Or.inr (top_unique fun y _ => by simpa only [div_mul_cancel₀ _ hx0] using hω (y/x) x hx)

/-- Borel invariant event used to restrict the measure. -/
def spanFull (G : Set A) : Prop := ∀ x, spanTest G x

theorem measurable_spanFull : Measurable spanFull := Measurable.forall measurable_spanTest

theorem spanFull_iff (H : AddSubgroup A) : spanFull (H : Set A) ↔ ratHull H = ⊤ :=
  ⟨fun h => top_unique fun x _ => h x, fun h x => show x ∈ ratHull H from h ▸ trivial⟩

theorem spanFull_pull (G : Set A) {u : A} (hu : u ≠ 0) : spanFull {z | u*z ∈ G} ↔ spanFull G := by
  constructor
  · intro h x
    simpa only [← mul_div_assoc, mul_div_cancel_left₀ _ hu] using (spanTest_pull G u (x/u)).mp (h _)
  · intro h x
    exact (spanTest_pull G u x).mpr (h _)

/-- On the invariant full-span event, the original subgroup is full almost surely.
This uses the factorial/two-unit-parents argument of `HNAudit.full_of_integer_member`
on an unnormalized restriction (so the zero-mass case requires no exception). -/
theorem ae_top_of_spanFull (hinv : RotationInvariant μ H)
    (hm : ∀ z : A, MeasurableSet {ω | z ∈ H ω}) :
    ∀ᵐ ω ∂μ, spanFull (H ω : Set A) → H ω = ⊤ := by
  let B : Set Ω := {ω | spanFull (H ω : Set A)}
  have hM : Measurable fun ω => (H ω : Set A) :=
    measurable_set_iff.mpr fun x => measurableSet_setOfPred.mp (hm x)
  have hB : MeasurableSet B := (measurable_spanFull.comp hM).setOf
  apply (ae_restrict_iff' hB).mp
  apply HNAudit.full_of_integer_member (μ.restrict B) H hm
  · intro z u hu
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    let T : Set (Set A) := {G | z ∉ G ∧ spanFull G}
    have hT : MeasurableSet T := ((measurable_set_mem z).not.and measurable_spanFull).setOf
    have he := hinv.test hm u hu T hT
    change μ {ω | u*z ∉ H ω ∧ spanFull {v | u*v ∈ (H ω : Set A)}} =
      μ {ω | z ∉ H ω ∧ spanFull (H ω : Set A)} at he
    simp only [spanFull_pull _ hu0, mul_comm u z] at he
    have hnot (y : A) : MeasurableSet {ω | y ∉ H ω} := (hm y).compl
    rw [Measure.restrict_apply (hnot (z*u)), Measure.restrict_apply (hnot z)]
    exact he
  · apply (ae_restrict_iff' hB).mpr
    refine .of_forall fun ω (h : spanFull (H ω : Set A)) => ?_
    obtain ⟨n,hn,hmem⟩ := h 1
    exact ⟨n,hn, by simpa only [mul_one, SetLike.mem_coe] using hmem⟩

/-- **O1, invariant random additive subgroup rigidity** for the actual plane of
complex algebraic numbers. For a measurable-coordinate random additive subgroup,
invariance of its joint membership law under every algebraic unit rotation forces
the subgroup to be trivial or the entire algebraic plane almost surely. -/
theorem subgroup_rigidity (μ : Measure Ω) [IsFiniteMeasure μ] (H : Ω → AddSubgroup A)
    (hm : ∀ z : A, MeasurableSet {ω | z ∈ H ω}) (hinv : RotationInvariant μ H) :
    ∀ᵐ ω ∂μ, H ω = ⊥ ∨ H ω = ⊤ := by
  filter_upwards [ae_ratHull_bot_or_top hinv hm, ae_top_of_spanFull hinv hm] with ω hd hf
  rcases hd with h0 | h1
  · left
    apply ((H ω).eq_bot_iff_forall).mpr
    intro x hx
    have hmem := subset_ratHull (H ω) hx
    exact (Submodule.mem_bot ℚ).mp (h0 ▸ hmem)
  · exact Or.inr (hf ((spanFull_iff _).mpr h1))

end
end HNFormal
