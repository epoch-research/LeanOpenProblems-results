import Mathlib

/-!
# The compact character group of a discrete additive group

No ambient topology on the site group is used. The dual is a closed subgroup of
an actual product of circles, with its compact topology and its **Borel** σ-algebra.
The Fourier convention is the positive phase `e a x = exp(2πi x(a))`.
-/

noncomputable section

open Function Set MeasureTheory Topology Submodule
open scoped ComplexConjugate

namespace HNWork.Dual

abbrev T := AddCircle (1 : ℝ)

/-- The equations cutting out the discrete dual in the product of circles. -/
def group (A : Type*) [AddCommGroup A] : AddSubgroup (A → T) where
  carrier := {x | x 0 = 0 ∧ ∀ a b, x (a + b) = x a + x b}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨by simp [hx, hy], fun a b ↦ by simp [hx', hy', add_add_add_comm]⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨by simp [hx], fun a b ↦ by simp [hx', add_comm]⟩

abbrev X (A : Type*) [AddCommGroup A] := ↥(group A)

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem mem_group {x : A → T} : x ∈ group A ↔ x 0 = 0 ∧ ∀ a b, x (a + b) = x a + x b := Iff.rfl

/-- Bundle the same function as an additive homomorphism. -/
def hom (x : X A) : A →+ T := ⟨⟨x.val, x.property.1⟩, x.property.2⟩

@[simp] theorem hom_apply (x : X A) (a : A) : hom x a = x.val a := rfl

def ofHom (f : A →+ T) : X A := ⟨f, f.map_zero, f.map_add⟩

@[simp] theorem hom_ofHom (f : A →+ T) : hom (ofHom f) = f := rfl
@[simp] theorem ofHom_hom (x : X A) : ofHom (hom x) = x := rfl

@[fun_prop] theorem continuous_eval (a : A) : Continuous fun x : X A ↦ x.val a :=
  (continuous_apply a).comp continuous_subtype_val

/-- Pullback on characters, contravariant even for noninjective site homomorphisms. -/
def precomp (f : A →+ B) : X B →+ X A where
  toFun x := ofHom ((hom x).comp f)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem precomp_apply (f : A →+ B) (x : X B) (a : A) :
    (precomp f x).val a = x.val (f a) := rfl

@[fun_prop] theorem continuous_precomp (f : A →+ B) : Continuous (precomp f) :=
  (continuous_pi fun a ↦ continuous_eval (f a)).subtype_mk _

theorem isClosed_group (A : Type*) [AddCommGroup A] : IsClosed (group A : Set (A → T)) := by
  change IsClosed {x : A → T | x 0 = 0 ∧ ∀ a b, x (a + b) = x a + x b}
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_eq (continuous_apply 0) continuous_const).inter <|
    isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_eq (continuous_apply _) <|
      (continuous_apply (A := fun _ : A ↦ T) a).add (continuous_apply b)

instance compactX : CompactSpace (X A) := isCompact_iff_compactSpace.mp (isClosed_group A).isCompact

/-- For uncountable `A` the product σ-algebra need not be the Borel σ-algebra. -/
instance measurableSpaceX : MeasurableSpace (X A) := borel (X A)
instance borelSpaceX : BorelSpace (X A) := ⟨rfl⟩

instance metrizableX [Countable A] : TopologicalSpace.MetrizableSpace (X A) :=
  (Topology.IsEmbedding.subtypeVal (p := fun x ↦ x ∈ group A)).metrizableSpace

instance polishX [Countable A] : PolishSpace (X A) := by
  let := TopologicalSpace.metrizableSpaceMetric (X A)
  infer_instance

/-- The circle-valued phase of the `a` coordinate. -/
def phase (a : A) (x : X A) : Circle := AddCircle.toCircle (x.val a)

@[fun_prop] theorem continuous_phase (a : A) : Continuous (phase a) :=
  AddCircle.continuous_toCircle.comp (continuous_eval a)

/-- The complex Fourier evaluation, bundled for Stone–Weierstrass and integration. -/
def e (a : A) : C(X A, ℂ) := ⟨fun x ↦ phase a x, continuous_subtype_val.comp (continuous_phase a)⟩

@[simp] theorem e_zero : e (0 : A) = 1 := by
  ext x; simp [e, phase, x.property.1]

@[simp] theorem e_apply_zero (a : A) : e a 0 = 1 := by change ((AddCircle.toCircle 0 : Circle) : ℂ) = _; simp

theorem e_add (a b : A) : e (a + b) = e a * e b := by
  ext x; simp [e, phase, x.property.2, AddCircle.toCircle_add]

theorem e_apply_add (a : A) (x y : X A) : e a (x + y) = e a x * e a y :=
  congrArg ((↑) : Circle → ℂ) (AddCircle.toCircle_add _ _)

theorem e_neg (a : A) : e (-a) = star (e a) := by
  ext x
  have h := (hom x).map_neg a
  change x.val (-a) = -x.val a at h
  change (↑(AddCircle.toCircle (x.val (-a))) : ℂ) = conj _
  rw [h, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]; rfl

@[simp] theorem norm_e (a : A) (x : X A) : ‖e a x‖ = 1 := Circle.norm_coe _

@[simp] theorem e_precomp (f : A →+ B) (a : A) (x : X B) : e a (precomp f x) = e (f a) x := rfl

/-- Normalized Haar, not a choice of normalization on a small compact neighborhood. -/
def haar (A : Type*) [AddCommGroup A] : Measure (X A) := Measure.addHaarMeasure ⊤
  deriving Measure.IsAddHaarMeasure

instance : IsProbabilityMeasure (haar A) := ⟨Measure.addHaarMeasure_self⟩

/-- The Fourier coefficient convention used throughout. -/
def coeff (μ : Measure (X A)) (a : A) : ℂ := ∫ x, e a x ∂μ

@[simp] theorem coeff_zero (μ : Measure (X A)) : coeff μ 0 = μ.real univ := by
  simp [coeff, measureReal_def]

theorem coeff_map_precomp (μ : Measure (X B)) (f : A →+ B) (a : A) :
    coeff (μ.map (precomp f)) a = coeff μ (f a) := by
  exact integral_map (continuous_precomp f).measurable.aemeasurable (e a).continuous.aestronglyMeasurable

/-- A separated site is orthogonal to the constant function under Haar. -/
theorem coeff_haar_eq_zero_of_exists {a : A} (h : ∃ x : X A, e a x ≠ 1) : coeff (haar A) a = 0 := by
  obtain ⟨y, hy⟩ := h
  have he := integral_add_right_eq_self (μ := haar A) (e a) y
  simp_rw [e_apply_add] at he
  rw [integral_mul_const] at he
  exact eq_zero_of_mul_eq_self_right hy he

/-- The faithful change of circle `ℚ/ℤ → ℝ/ℤ`. -/
def rationalCircleHom : AddCircle (1 : ℚ) →+ T :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp⟩)

theorem rationalCircleHom_eq_zero {q : AddCircle (1 : ℚ)} (h : rationalCircleHom q = 0) : q = 0 := by
  induction q using QuotientAddGroup.induction_on with
  | _ q =>
    change ((q : ℝ) : T) = 0 at h
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h
    apply (AddCircle.coe_eq_zero_iff _).mpr
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn ⊢
    exact_mod_cast hn

/-- Discrete characters separate nonzero sites, including torsion sites. -/
theorem exists_e_ne_one {a : A} (ha : a ≠ 0) : ∃ x : X A, e a x ≠ 1 := by
  obtain ⟨c,hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ha
  let f := rationalCircleHom.comp (c : A →+ AddCircle (1 : ℚ))
  refine ⟨ofHom f, fun h ↦ hc (rationalCircleHom_eq_zero ?_)⟩
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  rw [AddCircle.toCircle_zero]
  change ((AddCircle.toCircle (rationalCircleHom (c a))) : ℂ) = 1
  exact h

theorem coeff_haar (a : A) [Decidable (a = 0)] :
    coeff (haar A) a = if a = 0 then 1 else 0 := by
  split_ifs with ha
  · simp [ha]
  · exact coeff_haar_eq_zero_of_exists (exists_e_ne_one ha)

theorem e_sub_apply (i j : A) (x : X A) : e (i-j) x = e i x * conj (e j x) := by
  simp [sub_eq_add_neg, e_add, e_neg]

/-- Orthogonality in the actual Haar `L²` space. -/
theorem orthonormal_e : Orthonormal ℂ (fun a : A ↦ ContinuousMap.toLp 2 (haar A) ℂ (e a)) := by
  classical
  rw [orthonormal_iff_ite]; intro i j
  rw [MeasureTheory.ContinuousMap.inner_toLp]
  simp_rw [← e_sub_apply]
  change coeff (haar A) (j-i) = _
  rw [coeff_haar]; simp [sub_eq_zero, eq_comm]

/-- The trigonometric polynomials. -/
def trigAlgebra (A : Type*) [AddCommGroup A] : StarSubalgebra ℂ C(X A, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range e)
  star_mem' := by
    change Algebra.adjoin ℂ (range (e (A := A))) ≤ star (Algebra.adjoin ℂ (range e))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, rfl⟩
    exact Algebra.subset_adjoin ⟨-a, e_neg a⟩

theorem trigAlgebra_span : (trigAlgebra A).toSubalgebra.toSubmodule = span ℂ (range e) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro f hf
  refine Submonoid.closure_induction (fun _ ↦ id) ⟨0, e_zero⟩ ?_ hf
  rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a+b, e_add a b⟩

theorem trigAlgebra_separatesPoints : (trigAlgebra A).SeparatesPoints := by
  intro x y hxy
  obtain ⟨a, ha⟩ : ∃ a, x.val a ≠ y.val a := by
    contrapose! hxy; exact Subtype.ext (funext hxy)
  refine ⟨_, ⟨e a, Algebra.subset_adjoin ⟨a, rfl⟩, rfl⟩, fun h ↦ ha ?_⟩
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

/-- Complex Stone–Weierstrass in the uniform norm. -/
theorem span_e_closure : (span ℂ (range (e (A := A)))).topologicalClosure = ⊤ := by
  rw [← trigAlgebra_span]
  exact congrArg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ trigAlgebra_separatesPoints)

/-- The phases also have dense linear span in `L²` of any finite weakly regular law. -/
theorem span_eLp_closure (μ : Measure (X A)) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    (span ℂ (range (fun a : A ↦ ContinuousMap.toLp 2 μ ℂ (e a)))).topologicalClosure = ⊤ := by
  convert! (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by norm_num)).topologicalClosure_map_submodule
    (span_e_closure (A := A))
  rw [Submodule.map_span, ← range_comp]; rfl

/-- Integration on the Banach space of complex continuous functions. -/
def integralCLM (μ : Measure (X A)) [IsFiniteMeasure μ] : C(X A, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

@[simp] theorem integralCLM_apply (μ : Measure (X A)) [IsFiniteMeasure μ] (p : C(X A, ℂ)) :
    integralCLM μ p = ∫ x, p x ∂μ := by
  change L1.integralCLM' ℂ _ = _
  rw [← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (p.coeFn_toLp μ)

/-- Fourier uniqueness for finite regular Borel measures. For countable `A` regularity
of every finite Borel measure is supplied by typeclass inference. -/
theorem measure_ext {μ ν : Measure (X A)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.Regular] [ν.Regular] (h : ∀ a, coeff μ a = coeff ν a) : μ = ν := by
  have he : integralCLM μ = integralCLM ν := by
    apply ContinuousLinearMap.ext_on (s := range e)
    · exact Submodule.dense_iff_topologicalClosure_eq_top.mpr span_e_closure
    · rintro _ ⟨a,rfl⟩; simpa only [integralCLM_apply, coeff] using h a
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C(X A, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hg := DFunLike.congr_fun he g
  simpa [g, integral_complex_ofReal] using hg

/-- Invariance of the coefficients implies invariance of the measure. -/
theorem measurePreserving_precomp (μ : Measure (X A)) [IsFiniteMeasure μ] [μ.Regular]
    (f : A →+ A) (h : ∀ a, coeff μ (f a) = coeff μ a) : MeasurePreserving (precomp f) μ μ := by
  have : (μ.map (precomp f)).InnerRegularCompactLTTop :=
    Measure.InnerRegularCompactLTTop.map_of_continuous (continuous_precomp f)
  exact ⟨(continuous_precomp f).measurable, measure_ext fun a ↦ (coeff_map_precomp μ f a).trans (h a)⟩

end HNWork.Dual
