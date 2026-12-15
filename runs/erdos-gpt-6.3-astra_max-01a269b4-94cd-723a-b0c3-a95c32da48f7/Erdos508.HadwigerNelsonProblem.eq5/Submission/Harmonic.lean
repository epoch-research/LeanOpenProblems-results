import Mathlib

/-!
# Algebraic points and their character space

We keep the ordinary norm on the field `A` of complex algebraic numbers.
For its compact dual `X` we take **all** additive characters, without
assuming any continuity on the field. Only pointwise convergence of
characters is used in the topology of `X`.
-/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace HN.Harm

abbrev A : Type := ↥(algebraicClosure ℚ ℂ)

instance countableA : Countable A := by
  apply Set.countable_coe_iff.mpr
  exact (Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.mp h

instance algebraicA : Algebra.IsAlgebraic ℚ A := algebraicClosure.isAlgebraic ℚ ℂ

instance : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
instance : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ

@[simp, norm_cast] lemma coeA_ofNat (n : ℕ) [n.AtLeastTwo] : ((ofNat(n) : A) : ℂ) = ofNat(n) :=
  map_ofNat (algebraicClosure ℚ ℂ).val n

lemma norm_coeA (a : A) : ‖(a : ℂ)‖ = ‖a‖ := rfl

def ii : A := ⟨Complex.I, by
  rw [mem_algebraicClosure_iff']
  apply IsIntegral.of_pow (n := 2) (by norm_num)
  rw [Complex.I_sq]
  exact (isIntegral_one).neg⟩

@[simp] lemma coe_ii : (ii : ℂ) = Complex.I := rfl
@[simp] lemma ii_sq : ii ^ 2 = -1 := by
  apply Subtype.ext
  simp

@[simp] lemma ii_mul : ii * ii = -1 := by rw [← sq, ii_sq]
@[simp] lemma norm_ii : ‖ii‖ = 1 := Complex.norm_I

abbrev X := AddChar A Circle

instance topX : TopologicalSpace X := TopologicalSpace.induced (fun χ : X => χ.toFun) inferInstance

lemma embedX : Topology.IsEmbedding (fun χ : X => χ.toFun) :=
  ⟨⟨rfl⟩, fun _ _ h => AddChar.ext _ _ (fun z => congrFun h z)⟩

instance : T2Space X := embedX.t2Space
instance : SecondCountableTopology X := embedX.secondCountableTopology

instance : CompactSpace X := by
  rw [← isCompact_univ_iff, embedX.isCompact_iff, image_univ]
  have hr : range (fun χ : X => χ.toFun) =
      {f : A → Circle | f 0 = 1} ∩ ⋂ a : A, ⋂ b : A, {f : A → Circle | f (a+b) = f a * f b} := by
    ext f
    simp only [mem_range, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨χ,rfl⟩
      exact ⟨χ.map_zero_eq_one,χ.map_add_eq_mul⟩
    · rintro ⟨h0,ha⟩
      exact ⟨⟨f,h0,ha⟩,rfl⟩
  rw [hr]
  exact ((isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (continuous_apply _)
      (by fun_prop))).isCompact

instance : PolishSpace X := by
  let _ := embedX.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric X
  infer_instance

instance mX : MeasurableSpace X := borel _
instance : BorelSpace X := ⟨rfl⟩

lemma continuous_char_iff {T : Type*} [TopologicalSpace T] {f : T → X} :
    Continuous f ↔ ∀ z : A, Continuous fun t => f t z := by
  rw [embedX.isInducing.continuous_iff, continuous_pi_iff]; rfl

@[fun_prop] lemma continuous_char (z : A) : Continuous fun χ : X => χ z :=
  continuous_char_iff.mp continuous_id z

instance : IsTopologicalGroup X where
  continuous_mul := continuous_char_iff.mpr fun z =>
    ((continuous_char z).comp continuous_fst).mul ((continuous_char z).comp continuous_snd)
  continuous_inv := continuous_char_iff.mpr fun z => continuous_char (-z)

/-- Complex character evaluation. -/
def ev (z : A) (χ : X) : ℂ := χ z

@[fun_prop] lemma continuous_ev (z : A) : Continuous (ev z) :=
  (show Continuous (fun u : Circle => (u : ℂ)) from continuous_subtype_val).comp (continuous_char z)

@[simp] lemma ev_norm (z : A) (χ : X) : ‖ev z χ‖ = 1 := Circle.norm_coe _
@[simp] lemma ev_zero (χ : X) : ev 0 χ = 1 := by simp [ev]
lemma ev_add (z w : A) (χ : X) : ev (z+w) χ = ev z χ * ev w χ := by
  rw [ev, χ.map_add_eq_mul]; rfl
lemma ev_neg (z : A) (χ : X) : ev (-z) χ = conj (ev z χ) := by
  rw [ev, χ.map_neg_eq_inv, Circle.coe_inv_eq_conj]; rfl
lemma ev_sub (z w : A) (χ : X) : ev (z-w) χ = ev z χ * conj (ev w χ) := by
  rw [sub_eq_add_neg, ev_add, ev_neg]
lemma ev_mul (z : A) (χ ψ : X) : ev z (χ * ψ) = ev z χ * ev z ψ := rfl
lemma ev_div (z : A) (χ ψ : X) : ev z (χ / ψ) = ev z χ * conj (ev z ψ) := by
  change ev z χ * ev (-z) ψ = _
  rw [ev_neg]
lemma ev_nsmul (n : ℕ) (z : A) (χ : X) : ev (n • z) χ = ev z χ ^ n := by
  rw [ev, χ.map_nsmul_eq_pow]; rfl
lemma ev_eq_one {z : A} {χ : X} : ev z χ = 1 ↔ χ z = 1 := Circle.coe_eq_one

lemma integrable_ev (z : A) (μ : Measure X) [IsFiniteMeasure μ] : Integrable (ev z) μ :=
  .of_bound (continuous_ev z).aestronglyMeasurable 1 (.of_forall fun χ => (ev_norm z χ).le)

def act (u : A) (χ : X) : X := χ.mulShift u
@[simp] lemma act_apply (u : A) (χ : X) (z : A) : act u χ z = χ (u*z) := rfl
@[simp] lemma ev_act (z u : A) (χ : X) : ev z (act u χ) = ev (u*z) χ := rfl
@[simp] lemma act_one (χ : X) : act 1 χ = χ := by ext; simp
lemma act_mul (u v : A) (χ : X) : act (u*v) χ = act u (act v χ) := by
  apply AddChar.ext; intro z; simp [mul_assoc, mul_left_comm]
@[fun_prop] lemma continuous_act (u : A) : Continuous (act u) :=
  continuous_char_iff.mpr (fun z => continuous_char (u*z))

/-- Invariance under the full group of rotations with algebraic coefficients. -/
def Radial (μ : Measure X) : Prop := ∀ u : A, ‖u‖ = 1 → MeasurePreserving (act u) μ μ

end HN.Harm
