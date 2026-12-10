import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Coordinate changes for affine apexes of homogeneous cones

Transport a homogeneous polynomial through a new frame by pulling back along
its inverse.  Equations at translated generic points remain equations, even
after extending the coefficient field.  The same polynomial and frame work for
every choice of generic point and apex, and the cone degree is unchanged.
-/

namespace Erdos1083.ConeCoordinate

open Matrix MvPolynomial

variable {ι K E : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Pull a polynomial back along a linear substitution. -/
noncomputable def pull (M : Matrix ι ι K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  bind₁ M.toMvPolynomial

omit [DecidableEq ι] in
lemma pull_comp (A B : Matrix ι ι K) : (pull B).comp (pull A) = pull (A*B) := by
  unfold pull; simp_rw [bind₁_comp_bind₁, ← Matrix.toMvPolynomial_mul]

lemma pull_one : pull (1 : Matrix ι ι K) = AlgHom.id K _ := by simp [pull]

/-- Row-independence is an alternative input for the frame. -/
lemma det_unit_of_rows (M : Matrix ι ι K) (hM : LinearIndependent K M.row) : IsUnit M.det :=
  (M.isUnit_iff_isUnit_det).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hM)

/-- Change a cone's coordinate expression so its values at `M x` are its original values at `x`. -/
noncomputable def reframe (M : Matrix ι ι K) (hM : IsUnit M.det) :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (pull M⁻¹) (pull M) (by rw [pull_comp, M.mul_nonsing_inv hM, pull_one])
    (by rw [pull_comp, M.nonsing_inv_mul hM, pull_one])

lemma reframe_homogeneous (M : Matrix ι ι K) (hM : IsUnit M.det)
    {F : MvPolynomial ι K} {h : ℕ} (hF : F.IsHomogeneous h) :
    (reframe M hM F).IsHomogeneous h := by
  change (aeval M⁻¹.toMvPolynomial F).IsHomogeneous h
  simpa only [one_mul] using hF.aeval M⁻¹.toMvPolynomial M⁻¹.toMvPolynomial_isHomogeneous

lemma reframe_ne_zero (M : Matrix ι ι K) (hM : IsUnit M.det)
    {F : MvPolynomial ι K} (hF : F ≠ 0) : reframe M hM F ≠ 0 := by
  exact ((reframe M hM).map_ne_zero_iff).mpr hF

lemma reframe_irreducible (M : Matrix ι ι K) (hM : IsUnit M.det)
    {F : MvPolynomial ι K} (hF : Irreducible F) : Irreducible (reframe M hM F) :=
  hF.map (reframe M hM)

variable [CommRing E] [Algebra K E]

/-- New coordinates at points over an arbitrary algebra, with rows specified over the constants. -/
noncomputable def coords (M : Matrix ι ι K) (x : ι → E) : ι → E :=
  M.map (algebraMap K E) *ᵥ x

omit [DecidableEq ι] in
lemma coords_apply (M : Matrix ι ι K) (x : ι → E) (i : ι) :
    coords M x i = ∑ j, M i j • x j := by
  simp [coords, Matrix.mulVec, dotProduct, Algebra.smul_def]

omit [DecidableEq ι] in
lemma eval_pull (M : Matrix ι ι K) (x : ι → E) (F : MvPolynomial ι K) :
    aeval x (pull M F) = aeval (coords M x) F := by
  rw [pull, aeval_bind₁]
  congr 2
  funext i
  change eval₂ (algebraMap K E) x _ = _
  rw [eval₂_eq_eval_map, ← M.toMvPolynomial_map, Matrix.toMvPolynomial_eval_eq_apply]
  rfl

omit [DecidableEq ι] in
lemma coords_comp (A B : Matrix ι ι K) (x : ι → E) :
    coords A (coords B x) = coords (A*B) x := by
  simp only [coords, Matrix.mulVec_mulVec, Matrix.map_mul]

lemma coords_one (x : ι → E) : coords (1 : Matrix ι ι K) x = x := by
  simp only [coords, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

/-- Evaluation is equivariant over all algebras. -/
lemma eval_reframe (M : Matrix ι ι K) (hM : IsUnit M.det) (x : ι → E)
    (F : MvPolynomial ι K) : aeval (coords M x) (reframe M hM F) = aeval x F := by
  change aeval (coords M x) (pull M⁻¹ F) = _
  rw [eval_pull, coords_comp, M.nonsing_inv_mul hM, coords_one]

omit [DecidableEq ι] in
/-- With `x` over the extension and `a` over the constants, transforming the
shifted coordinates commutes with forming their difference. -/
lemma coords_apex (M : Matrix ι ι K) (x : ι → E) (a : ι → K) :
    coords M (fun j => x j - algebraMap K E (a j)) =
      fun i => coords M x i - algebraMap K E ((M *ᵥ a) i) := by
  change M.map _ *ᵥ (x - (algebraMap K E) ∘ a) = _
  funext i
  rw [Matrix.mulVec_sub, RingHom.map_mulVec]
  rfl

/-- At a point over any extension, the cone equation is preserved exactly,
including when it is taken on the difference from an affine apex. -/
theorem eval_reframe_apex (M : Matrix ι ι K) (hM : IsUnit M.det)
    (x : ι → E) (a : ι → K) (F : MvPolynomial ι K) :
    aeval (fun i => coords M x i - algebraMap K E ((M *ᵥ a) i)) (reframe M hM F) =
      aeval (fun j => x j - algebraMap K E (a j)) F := by
  rw [← coords_apex, eval_reframe]

/-- Simultaneous transformed cone for all relevant generic and actual points at an apex. -/
theorem exists_homogeneous_cone (M : Matrix ι ι K) (hM : IsUnit M.det)
    {h : ℕ} {F : MvPolynomial ι K} (hF : F ≠ 0) (hh : F.IsHomogeneous h) :
    ∃ G : MvPolynomial ι K, G ≠ 0 ∧ G.IsHomogeneous h ∧
      (∀ (x : ι → E) (a : ι → K),
        aeval (fun i => coords M x i - algebraMap K E ((M *ᵥ a) i)) G =
          aeval (fun j => x j - algebraMap K E (a j)) F) :=
  ⟨_, reframe_ne_zero M hM hF, reframe_homogeneous M hM hh, fun x a => eval_reframe_apex M hM x a F⟩

end Erdos1083.ConeCoordinate
