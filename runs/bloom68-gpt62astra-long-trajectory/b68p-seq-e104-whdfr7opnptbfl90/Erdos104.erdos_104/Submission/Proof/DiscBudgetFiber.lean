import Submission.Proof.SpanWall

/-! # The finite and infinite clock fibers on the two fields

On the rational base each fiber is a singleton of multiplicity one. In the
extension its total multiplicity is the field degree. Keep the actual maps in
the scalar tower when pulling back the uniformizers, including `1/T`.
-/

namespace Audit104.DiscBudget
open Height LocalDeriv SpanWall Module
noncomputable section
open scoped Classical
variable (k F : Type*) [Field k] [Field F] [IsAlgClosed k] [CharZero k] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- Effective pullback of a rational base point, with all multiplicities. -/
def fiberDiv (a : Option k) : Div k F := poleDiv k (baseUniformizer (clock k F) a)⁻¹

@[simp] theorem fiberDiv_apply (a : Option k) (P : Place k F) :
    fiberDiv k F a P = ramificationIdx P (clock k F) a := P.pole_inv _

theorem mem_fiber (a : Option k) (P : Place k F) :
    P ∈ (fiberDiv k F a).support ↔ Above P (clock k F) a := by
  rw [Finsupp.mem_support_iff, fiberDiv_apply]
  change (P.ord _).toNat ≠ 0 ↔ 0 < P.ord _
  omega

@[simp] theorem degree_fiberDiv (a : Option k) : (fiberDiv k F a).degree = finrank (RatFunc k) F := by
  rw [fiberDiv, degree_poleDiv, height_inv]
  cases a <;> simp [baseUniformizer, height_clock]

omit [CharZero k] in
/-- Label of the base point under a normalized upstairs place. -/
def clockValue (P : Place k F) : Option k := (existsUnique_above P (clock_transcendental k F)).choose

omit [CharZero k] in
theorem clockValue_eq_iff (P : Place k F) (a : Option k) :
    clockValue k F P = a ↔ Above P (clock k F) a := by
  obtain ⟨ha,hu⟩ := (existsUnique_above P (clock_transcendental k F)).choose_spec
  exact ⟨fun e ↦ e ▸ ha, fun h ↦ (hu a h).symm⟩

theorem support_pairwiseDisjoint (U : Finset (Option k)) :
    (U : Set (Option k)).PairwiseDisjoint (fun a ↦ (fiberDiv k F a).support) := by
  intro a _ b _ hab
  exact Finset.disjoint_left.mpr fun P h₁ h₂ ↦ hab (((clockValue_eq_iff k F P a).2
    ((mem_fiber k F a P).1 h₁)).symm.trans ((clockValue_eq_iff k F P b).2 ((mem_fiber k F b P).1 h₂)))

/-- The rational function used on the **base** when applying the local bound. -/
def baseParam (a : Option k) : RatFunc k := baseUniformizer (clock k (RatFunc k)) a

omit [IsAlgClosed k] [CharZero k] [FunctionField k F] in
@[simp] theorem map_baseParam (a : Option k) :
    algebraMap (RatFunc k) F (baseParam k a) = baseUniformizer (clock k F) a := by
  cases a with
  | none => simp [baseParam, baseUniformizer, clock]
  | some a =>
    simp [baseParam, baseUniformizer, clock]
    exact (IsScalarTower.algebraMap_apply k (RatFunc k) F a).symm

private theorem exists_base_singleton (a : Option k) :
    ∃ Q : Place k (RatFunc k), fiberDiv k (RatFunc k) a = Finsupp.single Q 1 := by
  apply (Finsupp.sum_eq_one_iff _).mp
  change (fiberDiv k (RatFunc k) a).degree = 1
  simp

/-- All base places, without a separate classification axiom for valuations on `k(T)`. -/
def basePlace (a : Option k) : Place k (RatFunc k) := (exists_base_singleton k a).choose

theorem fiberDiv_base (a : Option k) : fiberDiv k (RatFunc k) a = Finsupp.single (basePlace k a) 1 :=
  (exists_base_singleton k a).choose_spec

theorem base_above_iff (a : Option k) (Q : Place k (RatFunc k)) :
    Above Q (clock k (RatFunc k)) a ↔ Q = basePlace k a := by
  rw [← mem_fiber, fiberDiv_base]; simp

theorem ord_baseParam (a : Option k) : (basePlace k a).ord (baseParam k a) = 1 := by
  have h := cast_ramificationIdx _ ((base_above_iff k a _).2 rfl)
  rw [← fiberDiv_apply, fiberDiv_base, Finsupp.single_eq_same, Nat.cast_one] at h
  exact h.symm

/-- `none` gives the pole of `T`, with its correct base multiplicity. -/
def basePlaceEquiv : Option k ≃ Place k (RatFunc k) where
  toFun := basePlace k
  invFun := clockValue k (RatFunc k)
  left_inv a := (clockValue_eq_iff ..).2 ((base_above_iff k a _).2 rfl)
  right_inv Q := ((base_above_iff k _ Q).1 ((clockValue_eq_iff ..).1 rfl)).symm

end
end Audit104.DiscBudget
