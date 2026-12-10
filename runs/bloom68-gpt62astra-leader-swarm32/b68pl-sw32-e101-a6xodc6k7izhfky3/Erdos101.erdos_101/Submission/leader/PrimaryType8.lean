import Mathlib
/-! Reconstruction of the coordinate field of a primary polynomial type.
The type need only be consistent on finite lists, not realized by one fixed
real sequence. No bounded-degree or common-field assumption on the real
witnesses is made. -/
namespace Erdos101.PrimaryType8
open MvPolynomial Filter
open scoped Classical nonZeroDivisors
noncomputable section

abbrev Poly (ι : Type*) := MvPolynomial ι ℚ

/-- The complete vanishing type may be taken from a limit rank diagram. -/
structure Diagram (ι : Type*) where
  zeroSet : Set (Poly ι)
  consistent : ∀ S : Finset (Poly ι), ∃ x : ι → ℝ, ∀ p ∈ S, aeval x p = 0 ↔ p ∈ zeroSet

namespace Diagram
variable {ι : Type*} (D : Diagram ι)

/-- The finitely tested vanishing decisions form a proper prime ideal. -/
def I : Ideal (Poly ι) where
  carrier := D.zeroSet
  zero_mem' := by
    obtain ⟨x,h⟩ := D.consistent {0}
    exact (h _ (by simp)).mp (map_zero _)
  add_mem' := by
    intro a b ha hb
    obtain ⟨x,h⟩ := D.consistent {a,b,a+b}
    rw [← h _ (by simp)]
    rw [map_add, (h a (by simp)).mpr ha, (h b (by simp)).mpr hb, add_zero]
  smul_mem' := by
    intro a b hb
    obtain ⟨x,h⟩ := D.consistent {b,a*b}
    change a*b ∈ D.zeroSet
    rw [← h _ (by simp), map_mul, (h b (by simp)).mpr hb, mul_zero]

instance prime : D.I.IsPrime := by
  classical
  apply Ideal.IsPrime.mk
  · rw [Ideal.ne_top_iff_one]
    obtain ⟨x,h⟩ := D.consistent {1}
    change 1 ∉ D.zeroSet
    simpa using (h 1 (by simp)).not.mp (by simp)
  · intro a b hab
    obtain ⟨x,h⟩ := D.consistent {a,b,a*b}
    have hab' := (h _ (by simp)).mpr hab
    obtain ha|hb := mul_eq_zero.mp ((map_mul (aeval x) a b).symm.trans hab')
    · exact .inl ((h _ (by simp)).mp ha)
    · exact .inr ((h _ (by simp)).mp hb)

abbrev CoordRing := (Poly ι) ⧸ D.I
abbrev CoordField := FractionRing D.CoordRing

/-- Named coordinates in the intrinsic fraction field. -/
def x (i : ι) : D.CoordField := algebraMap D.CoordRing D.CoordField (Ideal.Quotient.mk D.I (X i))

@[simp] theorem eval_x (p : Poly ι) : aeval D.x p = algebraMap D.CoordRing D.CoordField (Ideal.Quotient.mk D.I p) := by
  change aeval ((algebraMap D.CoordRing D.CoordField) ∘ fun i => Ideal.Quotient.mk D.I (X i)) p = _
  rw [aeval_algebraMap_apply, ← mkₐ_eq_aeval]
  rfl

@[simp] theorem eval_x_zero (p : Poly ι) : aeval D.x p = 0 ↔ p ∈ D.zeroSet := by
  rw [eval_x, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  rfl

/-- Every field element is a fraction of evaluated polynomials, with
nonzero denominator. -/
theorem rational (y : D.CoordField) : ∃ p q : Poly ι, aeval D.x q ≠ 0 ∧ aeval D.x p / aeval D.x q = y := by
  obtain ⟨p,q,hq,h⟩ := IsFractionRing.div_surjective D.CoordRing y
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨P,Q,?_,by simpa only [eval_x] using h⟩
  rw [eval_x, ne_eq, IsFractionRing.to_map_eq_zero_iff]
  exact nonZeroDivisors.ne_zero hq

theorem adjoin_all : IntermediateField.adjoin ℚ (Set.range D.x) = ⊤ := by
  let A := IntermediateField.adjoin ℚ (Set.range D.x)
  have ev (p : Poly ι) : aeval D.x p ∈ A := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simpa using A.add_mem hp hq
    | mul_X p i hp => simpa only [map_mul, aeval_X] using A.mul_mem hp (IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩)
  apply top_unique; intro y _
  obtain ⟨p,q,_,rfl⟩ := D.rational y
  exact A.div_mem (ev p) (ev q)


private abbrev Stage (ι : Type*) := Finset (Poly ι)
private abbrev Observed (ι : Type*) := Germ (atTop : Filter (Stage ι)) ℝ
private def witness (S : Stage ι) : ι → ℝ := (D.consistent S).choose

private theorem eventually_test (p : Poly ι) : ∀ᶠ S in atTop, aeval (D.witness S) p = 0 ↔ p ∈ D.zeroSet := by
  filter_upwards [eventually_ge_atTop ({p} : Stage ι)] with S h
  exact (D.consistent S).choose_spec p (h (by simp))

private theorem unit_germ_iff {J : Type*} {L : Filter J} (f : J → ℝ) :
    IsUnit (f : Germ L ℝ) ↔ ∀ᶠ j in L, f j ≠ 0 := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := h.exists_right_inv
    induction u using Germ.inductionOn with
    | h g =>
      rw [← Germ.coe_mul, ← Germ.coe_one] at hu
      filter_upwards [Germ.coe_eq.mp hu] with j hj
      change f j*g j = 1 at hj
      exact left_ne_zero_of_mul_eq_one hj
  · intro h
    apply IsUnit.of_mul_eq_one (↑(f⁻¹) : Germ L ℝ)
    rw [← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
    filter_upwards [h] with j hj
    exact mul_inv_cancel₀ hj

private def testsHom {J ν : Type*} (L : Filter J) (ys : J → ν → ℝ) : Poly ν →+* Germ L ℝ :=
  (Germ.coeRingHom L).comp (RingHom.pi fun s => (aeval (ys s)).toRingHom)

private def coordTests : D.CoordRing →+* Observed ι :=
  Ideal.Quotient.lift D.I (testsHom atTop D.witness) (by
    intro p hp
    change (↑(fun S => aeval (D.witness S) p) : Observed ι) = ((fun _ : Stage ι => (0:ℝ)) : Observed ι)
    exact Germ.coe_eq.mpr ((D.eventually_test p).mono fun _ h => h.mpr hp))

private theorem tests_unit (y : D.CoordRing⁰) : IsUnit (D.coordTests y.val) := by
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective y.val
  rw [← hp]
  change IsUnit (↑(fun S => aeval (D.witness S) p) : Observed ι)
  have hh : p ∉ D.zeroSet := fun h => nonZeroDivisors.ne_zero y.property (hp ▸ Ideal.Quotient.eq_zero_iff_mem.mpr h)
  exact (unit_germ_iff _).mpr ((D.eventually_test p).mono fun _ h => mt h.mp hh)

private def fieldTests : D.CoordField →+* Observed ι := IsLocalization.lift D.tests_unit

/-- Interface to the finitely-generated real-embedding theorem. -/
theorem exists_ultra_embedding : ∃ u : Ultrafilter (Finset (Poly ι)),
    Nonempty (D.CoordField →+* Germ u.toFilter ℝ) := by
  let u : Ultrafilter (Stage ι) := Ultrafilter.of atTop
  have hu : Tendsto id u.toFilter atTop := tendsto_id'.mpr (Ultrafilter.of_le atTop)
  let f : Observed ι →+* Germ u.toFilter ℝ := {
    toFun := fun g => g.compTendsto id hu
    map_one' := rfl
    map_mul' := fun a b => Germ.inductionOn₂ a b (fun _ _ => rfl)
    map_zero' := rfl
    map_add' := fun a b => Germ.inductionOn₂ a b (fun _ _ => rfl) }
  exact ⟨u, ⟨f.comp D.fieldTests⟩⟩

/-- Finite simultaneous polynomial tests on an arbitrary tuple of *field
values*, even ones not named among the primary coordinates, have a genuine
real witness. Realizability of denominators here follows from invertibility
of nonzero elements as germs; there is no archimedean or saturation axiom. -/
theorem finite_field_type {ν : Type*} (y : ν → D.CoordField) (S : Finset (Poly ν)) :
    ∃ w : ν → ℝ, ∀ p ∈ S, aeval w p = 0 ↔ aeval y p = 0 := by
  classical
  choose r hr using fun i : ν => (Quotient.exists_rep (D.fieldTests (y i)))
  let r' (s : Stage ι) (i : ν) : ℝ := r i s
  have H : testsHom atTop r' = D.fieldTests.comp (aeval y).toRingHom := by
    apply MvPolynomial.ringHom_ext' (RingHom.ext_rat ..)
    intro i
    show (↑(fun s => aeval (r' s) (X i)) : Observed ι) = D.fieldTests (aeval y (X i))
    simp only [aeval_X]
    exact hr i
  have h (p : Poly ν) : ∀ᶠ s in atTop, aeval (r' s) p = 0 ↔ aeval y p = 0 := by
    have h' : (↑(fun s => aeval (r' s) p) : Observed ι) = D.fieldTests (aeval y p) := RingHom.congr_fun H p
    by_cases hp : aeval y p = 0
    · rw [hp,map_zero] at h'
      have he := Germ.coe_eq.mp (show (↑(fun s => aeval (r' s) p) : Observed ι) = ((fun _ : Stage ι => (0:ℝ)) : Observed ι) from h')
      exact he.mono fun s hs => ⟨fun _ => hp, fun _ => hs⟩
    · have hu := (isUnit_iff_ne_zero.mpr hp).map D.fieldTests
      rw [← h'] at hu
      exact ((unit_germ_iff _).mp hu).mono fun s hs => ⟨False.elim ∘ hs, False.elim ∘ hp⟩
  obtain ⟨s,hs⟩ := ((eventually_all_finset S).mpr fun p _ => h p).exists
  exact ⟨r' s,hs⟩


/-- All nonzero sums of nonzero squares have eventually strictly positive
real tests. In particular the fraction field is formally real. -/
instance formallyReal : IsFormallyReal D.CoordField := by
  have sq {a : D.CoordField} (ha : a ≠ 0) :
      Germ.LiftPred (0 < ·) (D.fieldTests (a*a)) := by
    obtain ⟨f,hf⟩ := Quotient.exists_rep (D.fieldTests a)
    change (f : Observed ι) = D.fieldTests a at hf
    have hu := (isUnit_iff_ne_zero.mpr ha).map D.fieldTests
    rw [← hf] at hu
    rw [map_mul, ← hf, ← Germ.coe_mul]
    exact ((unit_germ_iff _).mp hu).mono (fun j hj => mul_self_pos.mpr hj)
  have add {a b : Observed ι} (ha : Germ.LiftPred (0 < ·) a) (hb : Germ.LiftPred (0 < ·) b) :
      Germ.LiftPred (0 < ·) (a+b) := by
    induction a using Germ.inductionOn with
    | h f =>
      induction b using Germ.inductionOn with
      | h g => exact (ha.and hb).mono (fun _ h => add_pos h.1 h.2)
  refine ⟨fun h => ?_⟩
  have H {a : D.CoordField} (ha : IsSumNonzeroSq a) : Germ.LiftPred (0 < ·) (D.fieldTests a) := by
    induction ha with
    | sq hn => exact sq hn
    | @sq_add a s hn _ ih =>
        rw [D.fieldTests.map_add (a*a) s]; exact add (sq hn) ih
  have bad := H h
  rw [map_zero] at bad
  exact lt_irrefl _ (Germ.liftPred_const_iff.mp (show Germ.LiftPred (0 < ·) ((0:ℝ) : Observed ι) from bad))

/-- Any finite seed capturing all named coordinates generates the *entire*
field as a finitely generated extension of the rationals. -/
theorem essFiniteType_of_seed (s : Finset ι)
    (h : ∀ i, D.x i ∈ IntermediateField.adjoin ℚ (D.x '' (s : Set ι))) :
    Algebra.EssFiniteType ℚ D.CoordField := by
  apply IntermediateField.fg_top_iff.mp
  have hh : IntermediateField.adjoin ℚ (D.x '' (s : Set ι)) = ⊤ := by
    apply top_unique
    rw [← D.adjoin_all, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i,rfl⟩
    exact h i
  exact IntermediateField.fg_def.mpr ⟨_,s.finite_toSet.image _,hh⟩

variable {κ : Type*} (E : Diagram κ) (e : ι ≃ κ)

/-- Invariance of the true algebraic type under relabeling (e.g. rerooting). -/
def Preserves : Prop := ∀ p : Poly ι, p ∈ D.zeroSet ↔ rename e p ∈ E.zeroSet

private theorem map_ideal (h : D.Preserves E e) :
    E.I = D.I.map (renameEquiv ℚ e).toRingHom := by
  let f := (renameEquiv ℚ e).toRingHom
  have hh : D.I = E.I.comap f := Ideal.ext (fun p => h p)
  rw [hh, Ideal.map_comap_of_surjective f (renameEquiv ℚ e).surjective]

/-- The field and its named values transform canonically along reroots.
The equivalence is a rational-algebra equivalence, not an isomorphism of
abstract combinatorial incidence graphs. -/
def relabel (h : D.Preserves E e) : D.CoordField ≃ₐ[ℚ] E.CoordField :=
    (IsFractionRing.ringEquivOfRingEquiv (D.I.quotientEquiv E.I (renameEquiv ℚ e).toRingEquiv
      (D.map_ideal E e h))).toRatAlgEquiv

@[simp] theorem relabel_x (h : D.Preserves E e) (i : ι) : D.relabel E e h (D.x i) = E.x (e i) := by
  change IsFractionRing.ringEquivOfRingEquiv (A := D.CoordRing) (B := E.CoordRing) (L := E.CoordField) (D.I.quotientEquiv E.I (renameEquiv ℚ e).toRingEquiv (D.map_ideal E e h)) (algebraMap D.CoordRing D.CoordField _) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change algebraMap E.CoordRing E.CoordField (Ideal.Quotient.mk E.I (rename e (X i))) = _
  rw [rename_X]; rfl

/-- Maps from the field are uniquely determined by the primary labels. -/
theorem field_ext {F : Type*} [Field F] [Algebra ℚ F] (f g : D.CoordField →ₐ[ℚ] F)
    (h : ∀ i, f (D.x i) = g (D.x i)) : f = g := by
  have hp : f.comp (aeval D.x) = g.comp (aeval D.x) := by
    apply MvPolynomial.algHom_ext; simpa only [AlgHom.comp_apply, aeval_X] using h
  apply AlgHom.ext; intro y
  obtain ⟨p,q,_,rfl⟩ := D.rational y
  simpa only [map_div₀, AlgHom.comp_apply] using congrArg₂ (·/·) (DFunLike.congr_fun hp p) (DFunLike.congr_fun hp q)

/-- Uniqueness also gives the cocycle law for any composition of reroots. -/
theorem unique_relabel (h : D.Preserves E e) :
    ∃! f : D.CoordField ≃ₐ[ℚ] E.CoordField, ∀ i, f (D.x i) = E.x (e i) := by
  refine ⟨D.relabel E e h, D.relabel_x E e h, ?_⟩
  intro f hf
  have hh := D.field_ext f.toAlgHom (D.relabel E e h).toAlgHom (fun i => (hf i).trans (D.relabel_x E e h i).symm)
  apply AlgEquiv.ext; intro z
  exact congrArg (fun g : D.CoordField →ₐ[ℚ] E.CoordField => g z) hh

end Diagram
end
end Erdos101.PrimaryType8
