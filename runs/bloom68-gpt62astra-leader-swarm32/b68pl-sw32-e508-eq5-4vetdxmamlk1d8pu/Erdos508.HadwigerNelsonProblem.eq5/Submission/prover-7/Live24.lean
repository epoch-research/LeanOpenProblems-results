import Submission.HullInvariant24

/-! The compact space of proper colorings and a stationary isotropic coloring law. -/
open MeasureTheory Set Topology
noncomputable section
namespace HN

/-- Proper colorings of the unit distance graph of `A`, with the product-subspace topology. -/
def Live (A : Type*) [NormedField A] (k : ℕ) := {c : A → Fin k //
  ∀ x y, ‖x-y‖ = 1 → c x ≠ c y}
namespace Live
variable {A : Type*} [NormedField A] {k : ℕ}

instance : TopologicalSpace (Live A k) := inferInstanceAs (TopologicalSpace (Subtype _))
instance : MeasurableSpace (Live A k) := borel _
instance : BorelSpace (Live A k) := ⟨rfl⟩

instance : CompactSpace (Live A k) := by
  change CompactSpace {c : A → Fin k // ∀ x y, ‖x-y‖ = 1 → c x ≠ c y}
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  have H (x y : A) : IsClosed {c : A → Fin k | c x ≠ c y} := by
    let f : (A→Fin k) → Fin k × Fin k := fun c ↦ (c x,c y)
    have hf : Continuous f := (continuous_apply x).prodMk (continuous_apply y)
    change IsClosed (f ⁻¹' {p : Fin k × Fin k | p.1 ≠ p.2})
    exact (isClosed_discrete _).preimage hf
  change IsClosed {c : A → Fin k | ∀ x y, ‖x-y‖ = 1 → c x ≠ c y}
  simpa only [← Set.ofPred_forall] using isClosed_iInter fun x : A ↦ isClosed_iInter fun y : A ↦
    isClosed_iInter fun _ : ‖x-y‖ = 1 ↦ H x y

instance : T2Space (Live A k) := inferInstanceAs (T2Space (Subtype _))
instance [Countable A] : TopologicalSpace.MetrizableSpace (Live A k) :=
  TopologicalSpace.MetrizableSpace.subtype (X := A → Fin k) _

/-- Translation of the input to a coloring. -/
def shift (a : A) (c : Live A k) : Live A k :=
  ⟨fun x ↦ c.val (x+a), fun x y h ↦ c.property _ _ (by simpa using h)⟩

/-- Rotation of the input to a coloring. -/
def rotate (u : A) (hu : ‖u‖=1) (c : Live A k) : Live A k :=
  ⟨fun x ↦ c.val (u*x), fun x y h ↦ c.property _ _ (by rwa [← mul_sub, norm_mul, hu, one_mul])⟩

@[simp] theorem shift_val (a x : A) (c : Live A k) : (shift a c).val x = c.val (x+a) := rfl
@[simp] theorem rotate_val (u : A) (hu) (x : A) (c : Live A k) :
    (rotate u hu c).val x = c.val (u*x) := rfl

theorem continuous_val : Continuous (fun c : Live A k ↦ c.val) := continuous_subtype_val

theorem continuous_shift (a : A) : Continuous (shift (k:=k) a) := by
  apply Continuous.subtype_mk
  apply continuous_pi; intro x
  exact (continuous_apply (x+a)).comp continuous_val

theorem continuous_rotate (u : A) (hu) : Continuous (rotate (k:=k) u hu) := by
  apply Continuous.subtype_mk
  apply continuous_pi; intro x
  exact (continuous_apply (u*x)).comp continuous_val

open HullProb in
/-- There is a probability on proper colorings invariant under every field translation and
multiplication by each unit-norm element. No regularity of the initial coloring is required. -/
theorem invariantLaw [Countable A] [Nonempty (Live A k)] :
    ∃ μ : ProbabilityMeasure (Live A k),
      (∀ a, MeasurePreserving (shift a) (μ : Measure (Live A k)) μ) ∧
      (∀ u hu, MeasurePreserving (rotate u hu) (μ : Measure (Live A k)) μ) := by
  let T (a : A) : C(Live A k, Live A k) := ⟨shift a, continuous_shift _⟩
  let R (u : {v : A // ‖v‖ = 1}) : C(Live A k, Live A k) := ⟨rotate u.val u.property, continuous_rotate _ _⟩
  have tcomm (a b : A) : (T a).comp (T b) = (T b).comp (T a) := by
    apply ContinuousMap.ext; intro c; apply Subtype.ext; funext x
    change c.val ((x+a)+b) = c.val ((x+b)+a)
    rw [add_right_comm]
  have rcomm (a b) : (R a).comp (R b) = (R b).comp (R a) := by
    apply ContinuousMap.ext; intro c; apply Subtype.ext; funext x
    change c.val (b.val*(a.val*x)) = c.val (a.val*(b.val*x))
    rw [mul_left_comm]
  have conjTR (a : A) (u) : (T a).comp (R u) = (R u).comp (T (u.val*a)) := by
    apply ContinuousMap.ext; intro c; apply Subtype.ext; funext x
    change c.val (u.val*(x+a)) = c.val (u.val*x+u.val*a)
    rw [mul_add]
  let Z := ProbabilityMeasure (Live A k)
  let μ0 : Z := ⟨Measure.dirac (Classical.choice ‹Nonempty (Live A k)›), inferInstance⟩
  obtain ⟨ν,_,hν⟩ := exists_common_fixed (S:= (univ : Set Z)) isClosed_univ ⟨μ0,mem_univ _⟩
    (fun _ _ _ ↦ mem_univ _) T (fun _ _ _ ↦ mem_univ _) tcomm
  let S := ⋂ a, fixSet (T a)
  have hmem μ : μ ∈ S ↔ ∀ a, push (T a) μ = μ := by simp [S,fixSet]
  obtain ⟨μ,hμ,hr⟩ := exists_common_fixed (S:=S) (isClosed_iInter fun a ↦ closed_fixSet (T a))
    ⟨ν,(hmem _).mpr hν⟩ (fun m hm n ↦ (hmem _).mpr (fun a ↦ avgFix (T a) m (fun j ↦
    ((hmem _).mp (hm j)) a) n)) R (fun u mu hμ₁ ↦ (hmem _).mpr fun a ↦ by
      rw [push_comp, conjTR, ← push_comp, ((hmem _).mp hμ₁) (u.val*a)]) rcomm
  refine ⟨μ, fun a ↦ ⟨(continuous_shift a).measurable, ?_⟩,
    fun u hu ↦ ⟨(continuous_rotate u hu).measurable, ?_⟩⟩
  · exact congrArg ProbabilityMeasure.toMeasure ((hmem _).mp hμ a)
  · exact congrArg ProbabilityMeasure.toMeasure (hr ⟨u,hu⟩)

end Live
end HN
