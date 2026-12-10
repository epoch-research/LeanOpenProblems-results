import Submission.FlexEndpoint27
import Submission.UniversalPivots27

/-!
# A projective chart over a single number field

The ambient field need not be finitely generated: it suffices that all entries of the
realization lie in one finitely generated subfield. After a change of coordinates, ratios
within each nonzero column eliminate the possibly unrelated column scales.
-/

namespace Erdos101.FlexEndpoint

variable {K R I : Type*} [Field K] [CharZero K]

/-- The algebraic elements of a finitely generated intermediate field form a number field,
viewed here as an intermediate field of the ambient extension. -/
private theorem numberField_algebraicClosure_inf (F : IntermediateField ℚ K) (hF : F.FG) :
    NumberField ↥(algebraicClosure ℚ K ⊓ F) := by
  let := F.algebra' (R' := ℚ)
  have : Algebra.EssFiniteType ℚ F := IntermediateField.essFiniteType_iff.mpr hF
  have : NumberField (algebraicClosure ℚ F) := FiniteConst27.numberField_algebraicClosure F
  have heq : (algebraicClosure ℚ F).map F.val = algebraicClosure ℚ K ⊓ F := by
    rw [← algebraicClosure.comap_eq_of_algHom F.val, IntermediateField.map_comap_eq,
      IntermediateField.fieldRange_val]
  rw [← heq]
  exact NumberField.of_ringEquiv _ _ ((algebraicClosure ℚ F).equivMap F.val).toRingEquiv

/-- A column defined over `F` and projectively defined over `G` can be scaled into `G ⊓ F`.
For a nonzero column, normalize a nonzero coordinate to one; leave the zero column alone. -/
private theorem exists_scale_mem_inf (F G : IntermediateField ℚ K) (v : R → K)
    (hv : ∀ j, v j ∈ F) {b : K} (hb : b ≠ 0) (hbv : ∀ j, b * v j ∈ G) :
    ∃ c : K, c ≠ 0 ∧ ∀ j, c * v j ∈ G ⊓ F := by
  classical
  by_cases hz : ∀ j, v j = 0
  · exact ⟨1, one_ne_zero, fun j ↦ by simp [hz j]⟩
  · obtain ⟨r, hr⟩ := not_forall.mp hz
    refine ⟨(v r)⁻¹, inv_ne_zero hr, fun j ↦ ?_⟩
    rw [inv_mul_eq_div]
    refine ⟨?_, F.div_mem (hv j) (hv r)⟩
    rw [← mul_div_mul_left _ _ hb]
    exact G.div_mem (hbv j) (hbv r)

/-- If the entries of `q` lie in one finitely generated subfield, the flex condition in `K`
gives a projective chart over a single number field in `K`. Only the row index is finite;
zero columns are allowed and no finite-generation hypothesis is imposed on `K`. -/
theorem exists_numberField_projective_chart_of_fg [Fintype R] [DecidableEq R]
    (q : Matrix R I K) (F₀ : IntermediateField ℚ K) (hfg : F₀.FG) (hq : ∀ j i, q j i ∈ F₀)
    (p : R → I) (hp : (q.submatrix id p).det ≠ 0)
    (hflex : ∀ D : Derivation ℚ K K, ∃ (B : Matrix R R K) (k : I → K),
      ∀ j i, D (q j i) = (B * q) j i + k i * q j i) :
    ∃ (C : IntermediateField ℚ K) (A : Matrix R R K) (b : I → K), NumberField C ∧
      IsUnit A ∧ (∀ i, b i ≠ 0) ∧ ∀ j i, b i * (A * q) j i ∈ C := by
  obtain ⟨A, b, hA, hb, halg⟩ := exists_algebraic_projective_chart q p hp hflex
  let s := Set.range (fun t : R × R ↦ A t.1 t.2)
  let F₁ := F₀ ⊔ IntermediateField.adjoin ℚ s
  have hfg₁ : F₁.FG := IntermediateField.fg_sup hfg
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
  have hA₁ (j r : R) : A j r ∈ F₁ :=
    (show IntermediateField.adjoin ℚ s ≤ F₁ from le_sup_right)
      (IntermediateField.subset_adjoin ℚ s ⟨(j, r), rfl⟩)
  have hq₁ (j : R) (i : I) : (A * q) j i ∈ F₁ := by
    rw [Matrix.mul_apply]
    exact F₁.sum_mem fun r _ ↦ F₁.mul_mem (hA₁ j r) ((show F₀ ≤ F₁ from le_sup_left) (hq r i))
  have hcol (i : I) := exists_scale_mem_inf F₁ (algebraicClosure ℚ K) (fun j ↦ (A * q) j i)
    (fun j ↦ hq₁ j i) (hb i) (fun j ↦ mem_algebraicClosure_iff.mpr (halg j i))
  choose c hc hmem using hcol
  exact ⟨algebraicClosure ℚ K ⊓ F₁, A, c, numberField_algebraicClosure_inf F₁ hfg₁,
    hA, hc, fun j i ↦ hmem i j⟩

end Erdos101.FlexEndpoint


/-
# Deriving the arithmetic envelope from scalar flexes

For a family `H` of marked line pencils, `flexSpace H m` consists of the functions on the
line labels that are affine in the slope `m` on each marked pencil. We pass from a
classification of two-component velocities to a simultaneous projectively algebraic model
for a basis of *all* scalar flexes. The original slopes may lie in a finitely generated
subfield of a much larger realization field (for instance the real numbers).
-/

namespace Erdos101.FlexLift

open UniversalPivots

variable {I E R K : Type*} [Field K]

/-- Scalar functions that are affine in the slope on each designated pencil of labels. -/
def flexSpace (H : E → Set I) (m : I → K) : Submodule K (I → K) where
  carrier z := ∀ e, ∃ a b : K, ∀ i ∈ H e, z i = a + b * m i
  zero_mem' := fun _ ↦ ⟨0, 0, by simp⟩
  add_mem' {x y} hx hy e := by
    obtain ⟨a, b, hab⟩ := hx e
    obtain ⟨c, d, hcd⟩ := hy e
    exact ⟨a+c, b+d, fun i hi ↦ by simp only [Pi.add_apply, hab i hi, hcd i hi]; ring⟩
  smul_mem' c z hz e := by
    obtain ⟨a, b, hab⟩ := hz e
    exact ⟨c*a, c*b, fun i hi ↦ by simp [hab i hi]; ring⟩

/-- At each marked event `e`, `dᵢ + tₑ uᵢ` must be affine in the slope on its incident lines. -/
def IsVelocity (H : E → Set I) (m : I → K) (t : E → K) (u d : I → K) : Prop :=
  ∀ e, ∃ a b : K, ∀ i ∈ H e, d i + t e * u i = a + b * m i

/-- Only the slope part of the infinitesimal projective model is needed for arithmetic descent:
`uᵢ = hᵢ + kᵢ mᵢ`, with `h` and `k` both scalar flexes. -/
def SlopeModel (H : E → Set I) (m : I → K) (t : E → K) : Prop :=
  ∀ u d : I → K, IsVelocity H m t u d →
    ∃ h ∈ flexSpace H m, ∃ k ∈ flexSpace H m, ∀ i, u i = h i + k i * m i

section Deriv

variable [CharZero K] {H : E → Set I} {m b : I → K} {t y : E → K}

/-- Derivations of a true concurrence give unrestricted velocities. -/
lemma derivation_isVelocity (hc : ∀ e i, i ∈ H e → b i + t e * m i = y e)
    (D : Derivation ℚ K K) : IsVelocity H m t (D ∘ m) (D ∘ b) := by
  intro e
  refine ⟨D (y e), -D (t e), fun i hi ↦ ?_⟩
  have hd := congrArg D (hc e i hi)
  rw [map_add, D.leibniz, smul_eq_mul, smul_eq_mul] at hd
  simp only [Function.comp_apply]
  linear_combination hd

/-- If `D mᵢ = hᵢ + kᵢ mᵢ`, differentiating an affine flex `z` gives another one after
subtracting `k z`. Only the scalar affine rule is used, and no parameter choices vary with `D`. -/
lemma corrected_derivative_mem (D : Derivation ℚ K K) {h k z : I → K}
    (hh : h ∈ flexSpace H m) (hk : k ∈ flexSpace H m) (hz : z ∈ flexSpace H m)
    (hD : ∀ i, D (m i) = h i + k i * m i) :
    (fun i ↦ D (z i) - k i * z i) ∈ flexSpace H m := by
  intro e
  obtain ⟨a, b, hab⟩ := hz e
  obtain ⟨ah, bh, habh⟩ := hh e
  obtain ⟨ak, bk, habk⟩ := hk e
  refine ⟨D a + b * ah - a * ak, D b + b * bh - a * bk, fun i hi ↦ ?_⟩
  change D (z i) - k i * z i = _
  rw [hab i hi, map_add, D.leibniz, smul_eq_mul, smul_eq_mul, hD, habh i hi, habk i hi]
  ring

/-- Every basis of the scalar flex space satisfies the simultaneous matrix flex identity. -/
theorem basis_derivation_flex [Fintype R] (g : Module.Basis R K (flexSpace H m))
    (hc : ∀ e i, i ∈ H e → b i + t e * m i = y e) (hv : SlopeModel H m t)
    (D : Derivation ℚ K K) : ∃ (B : Matrix R R K) (k : I → K),
      ∀ j i, D (basisRows g j i) = (B * basisRows g) j i + k i * basisRows g j i := by
  obtain ⟨h, hh, k, hk, hD⟩ := hv _ _ (derivation_isVelocity hc D)
  choose c hc' using fun j ↦ basisRows_exists_coeffs g
    (corrected_derivative_mem D hh hk (basisRows_mem g j) hD)
  exact ⟨Matrix.of c, k, fun j i ↦ sub_eq_iff_eq_add.mp (hc' j i)⟩

end Deriv

section Field

open Matrix

variable [CharZero K] [Fintype R] [DecidableEq R] {H : E → Set I} {m : I → K}

/-- The entries of any finite scalar-flex basis are in the field of the slopes and the entries of
one pivot block. Use a field-linear retraction onto this subfield; applying it entrywise gives
another flex with identical pivot values, so cannot change the basis row. -/
lemma basisRows_mem_of_pivots (g : Module.Basis R K (flexSpace H m)) (F : IntermediateField ℚ K)
    (hm : ∀ i, m i ∈ F) (p : R → I) (hp : ((basisRows g).submatrix id p).det ≠ 0)
    (hpF : ∀ j r, basisRows g j (p r) ∈ F) : ∀ j i, basisRows g j i ∈ F := by
  let incl := Algebra.linearMap F K
  obtain ⟨r, hr⟩ := incl.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective F K))
  let f : K →ₗ[F] K := incl.comp r
  have hfix (x : K) (hx : x ∈ F) : f x = x := by
    change incl (r (incl ⟨x, hx⟩)) = incl ⟨x, hx⟩
    exact congrArg incl (DFunLike.congr_fun hr (⟨x, hx⟩ : F))
  intro j
  let z := basisRows g j
  have hf : f ∘ z ∈ flexSpace H m := by
    intro e
    obtain ⟨a, b, he⟩ := basisRows_mem g j e
    refine ⟨f a, f b, fun i hi ↦ ?_⟩
    have hsm := f.map_smul (⟨m i, hm i⟩ : F) b
    change f (m i * b) = m i * f b at hsm
    simp only [Function.comp_apply, z, he i hi, map_add]
    rw [mul_comm b, hsm, mul_comm (m i)]
  have hdiff := (flexSpace H m).sub_mem hf (basisRows_mem g j)
  obtain ⟨c, hc⟩ := basisRows_exists_coeffs g hdiff
  let P := (basisRows g).submatrix id p
  have hcz : c = 0 := by
    apply Matrix.vecMul_injective_of_isUnit (A := P)
      ((Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hp))
    change c ᵥ* P = 0 ᵥ* P
    rw [Matrix.zero_vecMul]
    funext a
    change (∑ i, c i * basisRows g i (p a)) = 0
    rw [← hc]
    exact sub_eq_zero.mpr (hfix _ (hpF j a))
  intro i
  have hfixi : f (z i) = z i := by
    apply sub_eq_zero.mp
    have hi := hc i
    simp only [hcz, Pi.zero_apply, zero_mul, Finset.sum_const_zero, Pi.sub_apply,
      Function.comp_apply] at hi
    exact hi
  change z i ∈ F
  rw [← hfixi]
  exact (r (z i)).property

/-- An arbitrary finite basis of all scalar flexes lives in a single finitely generated subfield
as soon as all slopes do (we need not know the intercept or velocity coefficient fields). -/
lemma basisRows_fg_of_slopes (g : Module.Basis R K (flexSpace H m)) (F : IntermediateField ℚ K)
    (hf : F.FG) (hm : ∀ i, m i ∈ F) :
    ∃ F' : IntermediateField ℚ K, F'.FG ∧ ∀ j i, basisRows g j i ∈ F' := by
  obtain ⟨p, hp⟩ := basisRows_exists_pivots g
  let s := Set.range (fun j : R × R ↦ basisRows g j.1 (p j.2))
  let F' := F ⊔ IntermediateField.adjoin ℚ s
  refine ⟨F', IntermediateField.fg_sup hf
    (IntermediateField.fg_adjoin_of_finite <| Set.finite_range _), ?_⟩
  apply basisRows_mem_of_pivots g F' (fun i ↦ (show F ≤ F' from le_sup_left) (hm i)) p hp
  intro j a
  exact (show IntermediateField.adjoin ℚ s ≤ F' from le_sup_right)
    (IntermediateField.subset_adjoin ℚ s ⟨(j, a), rfl⟩)

/-- Arithmetic envelope input for the stationary argument: finitely generated slope field,
complete velocity classification, and a finite basis of all (unrestricted!) scalar flexes.
The ambient characteristic-zero field can be `ℝ`. Basis, intercept and event coordinates are
*not* assumed to lie in the finitely generated input field. -/
theorem basisRows_numberField (g : Module.Basis R K (flexSpace H m)) (F : IntermediateField ℚ K)
    (hf : F.FG) (hm : ∀ i, m i ∈ F) {b : I → K} {t y : E → K}
    (hc : ∀ e i, i ∈ H e → b i + t e * m i = y e) (hv : SlopeModel H m t) :
    ∃ (C : IntermediateField ℚ K) (A : Matrix R R K) (c : I → K), NumberField C ∧
      IsUnit A ∧ (∀ i, c i ≠ 0) ∧ ∀ j i, c i * (A * basisRows g) j i ∈ C := by
  obtain ⟨F', hf', hm'⟩ := basisRows_fg_of_slopes g F hf hm
  obtain ⟨p, hp⟩ := basisRows_exists_pivots g
  exact FlexEndpoint.exists_numberField_projective_chart_of_fg _ F' hf' hm' p hp
    (basis_derivation_flex g hc hv)

end Field

end Erdos101.FlexLift
