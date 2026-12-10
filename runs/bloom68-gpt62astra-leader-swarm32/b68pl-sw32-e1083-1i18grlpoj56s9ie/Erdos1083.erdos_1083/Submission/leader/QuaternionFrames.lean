import Submission.StudyCounting

/-! # Actual real rotation frames for the quaternion interpolation and counting estimates

The frame-selection step may produce an arbitrary real rotation matrix. Every such frame acts on
imaginary quaternions by real quaternion conjugation, in the same basis used by `TranslatedSplit`.
-/

noncomputable section
open scoped Quaternion Matrix RealInnerProductSpace
attribute [local instance low] Classical.propDecidable
open Matrix WithLp
namespace Erdos1083.StudyPackets

/-- Quaternion with zero scalar part and the given three imaginary coordinates. -/
def pureOf (x : Fin 3 → ℝ) : ℍ := ⟨0,x 0,x 1,x 2⟩

@[simp] lemma xyz_pureOf (x : Fin 3 → ℝ) : xyz (pureOf x) = x := by
  funext i; fin_cases i <;> rfl

@[simp] lemma pureOf_xyz (q : ℍ) : pureOf (xyz q) = q.im := rfl

/-- The scalar triple product of the three pure column quaternions detects orientation. -/
lemma col_triple_det (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (pureOf (M.col 0)*pureOf (M.col 1)*pureOf (M.col 2)).re = -M.det := by
  rw [det_fin_three]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  dsimp [pureOf, Matrix.col]
  ring

lemma conjugates_mul (r x y : ℍ) (hr : r ≠ 0) :
    (r*x*r⁻¹)*(r*y*r⁻¹) = r*(x*y)*r⁻¹ := by
  simp [mul_assoc, inv_mul_cancel_left₀ hr]

/-- Real matrix action interpreted with the Euclidean norm rather than the sup norm of a tuple. -/
def orthogonalAction {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ*M=1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (M.toEuclideanLin.isometryOfInner fun x y => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (M *ᵥ y.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) = _
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hM, one_mulVec,
      dotProduct_comm]).toLinearIsometryEquiv rfl

@[simp] lemma orthogonalAction_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ*M=1)
    (v : Fin n → ℝ) : orthogonalAction M hM (toLp 2 v) = toLp 2 (M *ᵥ v) := rfl

/-- Every determinant-one real orthogonal frame is actual quaternion conjugation. -/
theorem exists_quat_conjugating (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : Mᵀ*M=1) (hdet : M.det=1) :
    ∃ r : ℍ, r ≠ 0 ∧ ∀ x : Fin 3 → ℝ, pureOf (M *ᵥ x) = r*pureOf x*r⁻¹ := by
  obtain ⟨r,hr,hp|hn⟩ := euclidean3_motion_repr (orthogonalAction M hM)
  · exact ⟨r,hr,fun x => hp (toLp 2 x)⟩
  · exfalso
    let e := fun i : Fin 3 => pureOf (Pi.single i (1:ℝ))
    have he (i : Fin 3) : pureOf (M.col i) = -(r*(e i)*r⁻¹) := by
      have hi : pureOf (M *ᵥ Pi.single i 1) = -(r*e i*r⁻¹) := hn (toLp 2 (Pi.single i (1:ℝ)))
      simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul] using hi
    have he₃ : (e 0 * e 1 * e 2).re = -1 := by
      have e_col (i : Fin 3) : e i = pureOf ((1 : Matrix (Fin 3) (Fin 3) ℝ).col i) := by
        apply congrArg pureOf; ext j; simp [Matrix.col,Pi.single_apply,Matrix.one_apply]
      rw [e_col 0,e_col 1,e_col 2,col_triple_det,det_one]
    have hw : (pureOf (M.col 0)*pureOf (M.col 1)*pureOf (M.col 2)).re = 1 := by
      rw [he 0, he 1, he 2, neg_mul_neg, mul_neg, conjugates_mul _ _ _ hr, conjugates_mul _ _ _ hr,
        Quaternion.re_neg, re_mul_comm _ r⁻¹, inv_mul_cancel_left₀ hr, he₃, neg_neg]
    rw [col_triple_det, hdet] at hw
    norm_num at hw

/-- Real-coordinate version usable without assuming that `a` and `b` are pure. -/
theorem exists_quat_frame (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : Mᵀ*M=1) (hdet : M.det=1) :
    ∃ r : ℍ, r ≠ 0 ∧ ∀ a b : ℍ, xyz (b-r*a*r⁻¹) = xyz b - M *ᵥ xyz a := by
  obtain ⟨r,hr,hf⟩ := exists_quat_conjugating M hM hdet
  refine ⟨r,hr,fun a b => ?_⟩
  rw [map_sub]; congr 1
  have him : r*a.im*r⁻¹ = pureOf (M *ᵥ xyz a) := by simpa using (hf (xyz a)).symm
  have ha : a = (↑a.re : ℍ) + a.im := (Quaternion.re_add_im a).symm
  nth_rw 1 [ha]
  rw [mul_add, add_mul, him, Quaternion.mul_coe_eq_smul, smul_mul_assoc, mul_inv_cancel₀ hr,
     map_add, xyz_pureOf]
  suffices xyz (a.re • (1:ℍ)) = 0 by rw [this,zero_add]
  have h1 : xyz (1:ℍ) = 0 := by ext i; fin_cases i <;> rfl
  rw [map_smul,h1,smul_zero]

/-- Physical real SO(3)-frame interpolation, in ordinary three-vector coordinates. -/
def MatrixTranslatedSplit {Z : Type*} (a b : Z → Fin 3 → ℝ) (U : Finset Z) (k D : ℕ) : Prop :=
  ∀ C ⊆ U, ∃ A ⊆ C, C.card ≤ k*A.card ∧
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, Mᵀ*M=1 ∧ M.det=1 ∧ ∃ P : A → MvPolynomial (Fin 3) ℝ,
    (∀ i, (P i).totalDegree ≤ D) ∧ ∀ i j : A,
      MvPolynomial.eval (b i-M *ᵥ a i) (P j) = if i.val=j.val then 1 else 0

theorem translatedSplit_of_matrix {Z : Type*} {a b : Z → ℍ} {U : Finset Z} {k D : ℕ}
    (h : MatrixTranslatedSplit (xyz ∘ a) (xyz ∘ b) U k D) : TranslatedSplit a b U k D := by
  intro S hS
  obtain ⟨A,hA,hk,M,hM,hdet,P,hP,hδ⟩ := h S hS
  obtain ⟨r,hr,hf⟩ := exists_quat_frame M hM hdet
  exact ⟨A,hA,hk,r,hr,P,hP,fun i j => by rw [hf]; exact hδ i j⟩

end Erdos1083.StudyPackets
