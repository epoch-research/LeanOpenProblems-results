import Submission.HN.BochnerRiesz
import Submission.HN.BochnerUniqueness

/-! # Scalar spectral measures of discrete abelian unitary representations

For a family of commuting unitaries `T`, take the closed unital star-algebra they
generate inside the bounded operators. Pull the vector state through the inverse
Gelfand transform, apply Riesz–Markov–Kakutani, then push the result from the
spectrum onto the actual pointwise character space. No countability, continuity
of `T` in the site, or nonzero-vector hypotheses in the existence theorem.
-/

open Set MeasureTheory WeakDual
open scoped ComplexConjugate IsMulCommutative
noncomputable section
namespace HNFormal.Bochner

variable {G : Type*} [AddCommGroup G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem exists_phaseFactor {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (F : G → C(X, ℂ)) (h0 : F 0 = 1) (ha : ∀ a b, F (a+b) = F a * F b)
    (hs : ∀ a, star (F a) = F (-a)) :
    ∃ q : X → Dual G, Measurable q ∧ ∀ x a, phase a (q x) = F a x := by
  have hnorm (x : X) (a : G) : ‖F a x‖ = 1 := by
    have e : star (F a) * F a = 1 := by rw [hs, ← ha, neg_add_cancel, h0]
    have en := congrArg norm (DFunLike.congr_fun e x)
    change ‖star (F a x) * F a x‖ = ‖(1 : ℂ)‖ at en
    rw [norm_mul, norm_star, norm_one] at en
    nlinarith [norm_nonneg (F a x)]
  let c (x : X) (a : G) : Circle := ⟨F a x, mem_sphere_zero_iff_norm.mpr (hnorm x a)⟩
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  have ec (x : X) (a : G) : AddCircle.toCircle (e.symm (c x a)) = c x a := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]; exact e.apply_symm_apply _
  let q (x : X) : Dual G := ⟨fun a ↦ e.symm (c x a), by
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    rw [ec, AddCircle.toCircle_zero]
    change F 0 x = 1
    rw [h0]; rfl, by
    intro a b
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    rw [ec, AddCircle.toCircle_add, ec, ec]
    exact DFunLike.congr_fun (ha a b) x⟩
  refine ⟨q, (measurable_pi_lambda _ fun a ↦ ?_).subtype_mk, fun x a ↦ congrArg Subtype.val (ec x a)⟩
  exact (e.symm.continuous.comp ((F a).continuous.subtype_mk fun x ↦ (c x a).property)).measurable

private theorem exists_spectralMeasure_aux {A : Type*} [CommCStarAlgebra A]
    (ι : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (U : G → A)
    (h0 : U 0 = 1) (ha : ∀ a b, U (a+b) = U a * U b) (hs : ∀ a, star (U a) = U (-a)) (v : E) :
    ∃ μ : Measure (Dual G), IsFiniteMeasure μ ∧ ∀ a, ∫ w, phase a w ∂μ = inner ℂ v (ι (U a) v) := by
  let X := characterSpace ℂ A
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let L := gelfandStarTransform A
  let π : C(X, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E) := ι.comp L.symm.toStarAlgHom
  obtain ⟨ν, hν, hrep⟩ := exists_vectorMeasure π v
  let := hν
  obtain ⟨q, hq, hqphase⟩ := exists_phaseFactor (X := X) (fun a ↦ L (U a)) (by simp [h0])
    (fun a b ↦ by simp [ha]) (fun a ↦ by simp only [← map_star, hs])
  refine ⟨ν.map q, inferInstance, fun a ↦ ?_⟩
  rw [integral_map hq.aemeasurable (measurable_phase a).aestronglyMeasurable]
  simp_rw [hqphase]
  rw [hrep]
  change inner ℂ v (ι (L.symm (L (U a))) v) = _
  rw [L.symm_apply_apply]

/-- **Scalar spectral representation** for a vector in an arbitrary unitary
representation of a discrete abelian group. The integrand is definitionally
`(AddCircle.toCircle (w.val a) : ℂ)`. -/
theorem exists_spectralMeasure (T : G → (E →L[ℂ] E)) (h0 : T 0 = 1)
    (ha : ∀ a b, T (a+b) = T a * T b) (hs : ∀ a, star (T a) = T (-a)) (v : E) :
    ∃ μ : Measure (Dual G), IsFiniteMeasure μ ∧ ∀ a, ∫ w, phase a w ∂μ = inner ℂ v (T a v) := by
  let S := StarAlgebra.adjoin ℂ (Set.range T)
  have hc (a b : G) : T a * T b = T b * T a := by rw [← ha, ← ha, add_comm]
  have : IsMulCommutative S := StarAlgebra.isMulCommutative_adjoin ℂ
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact hc a b)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; rw [hs]; exact hc a (-b))
  let A := S.topologicalClosure
  let : CommRing A := S.commRingTopologicalClosure mul_comm
  let : CStarAlgebra A := StarSubalgebra.cstarAlgebra A (h_closed := S.isClosed_topologicalClosure)
  let : CommCStarAlgebra A := { }
  let U (a : G) : A := ⟨T a, S.le_topologicalClosure (StarAlgebra.subset_adjoin ℂ _ (mem_range_self a))⟩
  exact exists_spectralMeasure_aux A.subtype U (Subtype.ext h0)
    (fun a b ↦ Subtype.ext (ha a b)) (fun a ↦ Subtype.ext (hs a)) v

/-- For a countable group the spectral measure is unique. -/
theorem existsUnique_spectralMeasure [Countable G] (T : G → (E →L[ℂ] E)) (h0 : T 0 = 1)
    (ha : ∀ a b, T (a+b) = T a * T b) (hs : ∀ a, star (T a) = T (-a)) (v : E) :
    ∃! μ : Measure (Dual G), IsFiniteMeasure μ ∧ ∀ a, ∫ w, phase a w ∂μ = inner ℂ v (T a v) := by
  obtain ⟨μ, hμ, he⟩ := exists_spectralMeasure T h0 ha hs v
  refine ⟨μ, ⟨hμ, he⟩, fun ν ⟨hν, hνe⟩ ↦ ?_⟩
  exact measure_ext fun a ↦ (hνe a).trans (he a).symm

omit [CompleteSpace E] in
/-- The mass of the scalar spectral measure is the squared norm (including `v = 0`). -/
theorem spectral_mass (T : G → (E →L[ℂ] E)) (h0 : T 0 = 1) (v : E)
    {μ : Measure (Dual G)} [IsFiniteMeasure μ] (he : ∀ a, ∫ w, phase a w ∂μ = inner ℂ v (T a v)) :
    μ.real univ = ‖v‖ ^ 2 := by
  have e := congrArg Complex.re (he 0)
  simpa [h0, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using e

/-- The algebraic plane, with **no site topology** used in its representation. -/
abbrev K := ↥(algebraicClosure ℚ ℂ)
private theorem countableK : Countable K :=
  ((Algebraic.countable ℚ ℂ).mono fun _ ↦ mem_algebraicClosure_iff.mp).to_subtype

/-- Rotation on the concrete dual; definitionally the O3 `MomentDual.rotate`. -/
def rotate (u : K) (w : Dual K) : Dual K :=
  ⟨fun a ↦ w.val (a*u), by simp [w.property.1], fun a b ↦ by simp only [add_mul, w.property.2]⟩

lemma measurable_rotate (u : K) : Measurable (rotate u) :=
  (measurable_pi_lambda _ fun a ↦ measurable_eval (a*u)).subtype_mk

/-- Pullback of characters by a unit fixes their whole measure when it fixes their coefficients.
The implication actually works for every multiplier, even nonunits. -/
theorem map_rotate_eq {μ : Measure (Dual K)} [IsFiniteMeasure μ] (u : K)
    (h : ∀ a, ∫ w, phase (a*u) w ∂μ = ∫ w, phase a w ∂μ) : μ.map (rotate u) = μ := by
  let := countableK
  apply measure_ext
  intro a
  rw [integral_map (measurable_rotate u).aemeasurable (measurable_phase a).aestronglyMeasurable]
  exact h a

/-- The conclusion is invariance of the joint coordinate law, not only invariance of
each one-coordinate marginal. The conclusion has exactly the O3 `MomentRotationInvariant` form. -/
theorem jointLaw_rotate {μ : Measure (Dual K)} (u : K) (h : μ.map (rotate u) = μ) :
    μ.map (fun w (a : K) ↦ character w (a*u)) = μ.map (fun w (a : K) ↦ character w a) := by
  calc _ = (μ.map (rotate u)).map Subtype.val :=
         (Measure.map_map measurable_subtype_coe (measurable_rotate u)).symm
       _ = _ := by rw [h]; rfl

/-- O4a for the algebraic plane: the **finite rotation-invariant spectral measure**
on its discrete dual. The radiality assumption concerns only this vector's matrix coefficient. -/
theorem exists_radial_spectralMeasure (T : K → (E →L[ℂ] E)) (h0 : T 0 = 1)
    (ha : ∀ a b, T (a+b) = T a * T b) (hs : ∀ a, star (T a) = T (-a)) (v : E)
    (hr : ∀ a b : K, ‖(a : ℂ)‖ = ‖(b : ℂ)‖ → inner ℂ v (T a v) = inner ℂ v (T b v)) :
    ∃ μ : Measure (Dual K), IsFiniteMeasure μ ∧
      (∀ a, ∫ w, (AddCircle.toCircle (character w a) : ℂ) ∂μ = inner ℂ v (T a v)) ∧
      (∀ u : K, ‖(u : ℂ)‖ = 1 → μ.map (rotate u) = μ) := by
  obtain ⟨μ, hμ, he⟩ := exists_spectralMeasure T h0 ha hs v
  refine ⟨μ, hμ, he, fun u hu ↦ map_rotate_eq u (fun a ↦ ?_)⟩
  rw [he, he]
  apply hr
  change ‖(a : ℂ) * (u : ℂ)‖ = _
  rw [norm_mul, hu, mul_one]

end HNFormal.Bochner
