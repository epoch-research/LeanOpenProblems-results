import Submission.Core

/-!
The doubled-column pencil, its saturated cofactor kernel, and its fixed-basis gap.
The last column is `-2tB1`, not the undoubled column in `Core.rowMatrix`.
-/

open Matrix
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace Erdos1Counterexample

variable {m : ℕ}

/-- The doubled-column integer pencil used with `GapTwo`. -/
def doubledRow (B : Matrix (Fin m) (Fin m) ℤ) (t : ℤ) :
    Matrix (Fin m) (Fin m ⊕ Unit) ℤ :=
  Matrix.fromCols (1 + t • B)
    (Matrix.of fun i (_ : Unit) => -2 * t * (B *ᵥ (fun _ => 1)) i)

/-- Its positively oriented cofactor normal. -/
def doubledNormal (B : Matrix (Fin m) (Fin m) ℤ) (t : ℤ) :
    Fin m ⊕ Unit → ℤ :=
  Sum.elim ((2 * t) • ((1 + t • B).adjugate *ᵥ (B *ᵥ (fun _ => 1))))
    (fun _ => (1 + t • B).det)

/-- Cyclicity of `2 ones` makes the doubled pencil primitive on the chosen progression. -/
theorem doubledRow_surjective (B : Matrix (Fin m) (Fin m) ℤ) (t : ℤ)
    (hdiv : (krylov B (fun _ => 2)).det ∣ t) :
    Function.Surjective (doubledRow B t).mulVecLin := by
  let L := LinearMap.range (doubledRow B t).mulVecLin
  have hC (x : Fin m → ℤ) : (1 + t • B) *ᵥ x ∈ L := by
    refine ⟨Sum.elim x (fun _ => 0), ?_⟩
    change doubledRow B t *ᵥ Sum.elim x (fun _ => 0) = _
    rw [doubledRow, fromCols_mulVec_sumElim]
    rw [show (fun _ : Unit => (0 : ℤ)) = 0 from rfl, mulVec_zero, add_zero]
  have hv : (fun _ : Fin m => (2 : ℤ)) ∈ L := by
    refine ⟨Sum.elim (fun _ => 2) (fun _ => 1), ?_⟩
    change doubledRow B t *ᵥ Sum.elim (fun _ => 2) (fun _ => 1) = _
    rw [doubledRow, fromCols_mulVec_sumElim, add_mulVec, one_mulVec, smul_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fintype.sum_unique, mul_one]
    rw [← Finset.sum_mul]
    ring
  exact LinearMap.range_eq_top.mp
    (submodule_eq_top_of_krylov B _ t L hC hv hdiv)

/-- The cofactor normal is in the kernel with the required sign. -/
theorem doubledRow_mulVec_normal (B : Matrix (Fin m) (Fin m) ℤ) (t : ℤ) :
    doubledRow B t *ᵥ doubledNormal B t = 0 := by
  rw [doubledRow, doubledNormal, fromCols_mulVec_sumElim]
  rw [mulVec_smul (1 + t • B) (2 * t) ((1 + t • B).adjugate *ᵥ (B *ᵥ (fun _ => 1))),
    cofactor_equation]
  ext i
  simp [Matrix.mulVec, dotProduct]
  ring

@[simp] theorem doubledRow_transpose_inl (B : Matrix (Fin m) (Fin m) ℤ)
    (t : ℤ) (z : Fin m → ℤ) (i : Fin m) :
    ((doubledRow B t).transpose *ᵥ z) (Sum.inl i) =
      z i + t * (B.transpose *ᵥ z) i := by
  change ((1 + t • B).transpose *ᵥ z) i = _
  rw [transpose_add, transpose_smul, transpose_one, add_mulVec, one_mulVec,
    smul_mulVec]
  rfl

@[simp] theorem doubledRow_transpose_inr (B : Matrix (Fin m) (Fin m) ℤ)
    (t : ℤ) (z : Fin m → ℤ) (j : Unit) :
    ((doubledRow B t).transpose *ᵥ z) (Sum.inr j) =
      -2 * t * ∑ i, (B.transpose *ᵥ z) i := by
  simp only [doubledRow, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.fromCols_apply_inr, Matrix.of_apply, mul_one]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Over a field, a nonsingular first block and a nonzero normal's last
coordinate identify every vector in its orthogonal hyperplane with a row vector. -/
theorem rational_row_of_normal_kernel
    (R : Matrix (Fin m) (Fin m ⊕ Unit) ℚ) (b u : Fin m ⊕ Unit → ℚ)
    (hdet : (R.submatrix id Sum.inl).det ≠ 0)
    (hb : R *ᵥ b = 0) (hlast : b (Sum.inr ()) ≠ 0)
    (hu : b ⬝ᵥ u = 0) :
    ∃ z : Fin m → ℚ, R.transpose *ᵥ z = u := by
  let C := R.submatrix id Sum.inl
  have hunit : IsUnit C.transpose :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hdet))
  obtain ⟨z, hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit (u ∘ Sum.inl)
  have hleft (i : Fin m) : (R.transpose *ᵥ z) (Sum.inl i) = u (Sum.inl i) :=
    congrFun hz i
  have hrow : b ⬝ᵥ (R.transpose *ᵥ z) = 0 := by
    rw [dotProduct_transpose_mulVec, hb, dotProduct_zero]
  have hright : (R.transpose *ᵥ z) (Sum.inr ()) = u (Sum.inr ()) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, hleft] at hu hrow
    exact (mul_left_cancel₀ hlast) (by linarith)
  refine ⟨z, ?_⟩
  funext j
  rcases j with i | j
  · exact hleft i
  · cases j
    exact hright

/-- Primitivity upgrades the rational cofactor hyperplane to the full integer row lattice. -/
theorem doubledNormal_kernel (B : Matrix (Fin m) (Fin m) ℤ) (t : ℤ)
    (hdiv : (krylov B (fun _ => 2)).det ∣ t)
    (hdet : (1 + t • B).det ≠ 0)
    (u : Fin m ⊕ Unit → ℤ) (hu : doubledNormal B t ⬝ᵥ u = 0) :
    ∃ z : Fin m → ℤ, (doubledRow B t).transpose *ᵥ z = u := by
  let R := doubledRow B t
  let b := doubledNormal B t
  let f := Int.castRingHom ℚ
  have hdetQ : ((R.map f).submatrix id Sum.inl).det ≠ 0 := by
    have heq : (R.map f).submatrix id Sum.inl = (1 + t • B).map f := rfl
    rw [heq]
    change (f.mapMatrix (1 + t • B)).det ≠ 0
    rw [← RingHom.map_det]
    change ((1 + t • B).det : ℚ) ≠ 0
    exact_mod_cast hdet
  have hbQ : R.map f *ᵥ (fun j => f (b j)) = 0 := by
    funext i
    change (R.map f *ᵥ (f ∘ b)) i = 0
    rw [← RingHom.map_mulVec]
    have hi := congrFun (doubledRow_mulVec_normal B t) i
    change f ((doubledRow B t *ᵥ doubledNormal B t) i) = 0
    rw [hi, Pi.zero_apply, map_zero]
  have hlQ : f (b (Sum.inr ())) ≠ 0 := by
    change ((1 + t • B).det : ℚ) ≠ 0
    exact_mod_cast hdet
  have huQ : (fun j => f (b j)) ⬝ᵥ (fun j => f (u j)) = 0 := by
    have heq := congrArg f hu
    simpa [dotProduct, b] using heq
  obtain ⟨z, hz⟩ := rational_row_of_normal_kernel (R.map f)
    (fun j => f (b j)) (fun j => f (u j)) hdetQ hbQ hlQ huQ
  obtain ⟨T, hT⟩ := exists_right_inverse_of_surjective R (doubledRow_surjective B t hdiv)
  obtain ⟨v, hv⟩ := integral_coefficients_of_right_inverse R T hT z u hz
  refine ⟨v, ?_⟩
  rw [← hv] at hz
  funext j
  have hj := congrFun hz j
  change (R.transpose.map f *ᵥ (f ∘ v)) j = f (u j) at hj
  rw [← RingHom.map_mulVec] at hj
  change ((R.transpose *ᵥ v) j : ℚ) = (u j : ℚ) at hj
  exact_mod_cast hj

/-- A fixed integer bound for the inverse of the leading transpose, obtained
from the sum of the absolute adjugate entries. -/
theorem exists_coefficient_bound (B : Matrix (Fin m) (Fin m) ℤ)
    (hdet : 0 < B.det) :
    ∃ H : ℕ, ∀ (z : Fin m → ℤ) (M : ℤ), 0 ≤ M →
      (∀ i, |(B.transpose *ᵥ z) i| ≤ M) → ∀ i, |z i| ≤ (H : ℤ) * M := by
  classical
  let A := B.transpose.adjugate
  let H : ℕ := ∑ i, ∑ j, (A i j).natAbs
  have hH : (H : ℤ) = ∑ i, ∑ j, |A i j| := by
    simp [H]
  refine ⟨H, ?_⟩
  intro z M hM hx i
  have heq : B.det * z i = (A *ᵥ (B.transpose *ᵥ z)) i := by
    rw [mulVec_mulVec, show A * B.transpose = B.det • 1 by
      simp [A, adjugate_mul], smul_mulVec, one_mulVec]
    rfl
  calc
    |z i| ≤ B.det * |z i| := by
      exact le_mul_of_one_le_left (abs_nonneg _) (by omega)
    _ = |B.det * z i| := by rw [abs_mul, abs_of_pos hdet]
    _ = |∑ j, A i j * (B.transpose *ᵥ z) j| := by rw [heq]; rfl
    _ ≤ ∑ j, |A i j * (B.transpose *ᵥ z) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * M := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i, ∑ j, |A i j|) * M := by
      apply mul_le_mul_of_nonneg_right _ hM
      exact Finset.single_le_sum (fun j _ =>
        show (0 : ℤ) ≤ ∑ k, |A j k| from Finset.sum_nonneg (fun k _ => abs_nonneg (A j k)))
        (Finset.mem_univ i)
    _ = (H : ℤ) * M := by rw [hH]

/-- The leading `GapTwo` gap persists with loss at most the fixed inverse bound.
This formulation avoids a choice of vector norm or any dimension-dependent estimates. -/
theorem exists_doubled_gap_constant (B : Matrix (Fin m) (Fin m) ℤ)
    (hdet : 0 < B.det) (hgap : GapTwo B) :
    ∃ H : ℕ, ∀ (t q : ℤ), (H : ℤ) ≤ t → q ≤ 2 * (t - H) →
      ∀ z : Fin m → ℤ, (∀ j, |((doubledRow B t).transpose *ᵥ z) j| < q) → z = 0 := by
  classical
  obtain ⟨H, hH⟩ := exists_coefficient_bound B hdet
  refine ⟨H, ?_⟩
  intro t q ht hq z hu
  by_contra hz
  let x := B.transpose *ᵥ z
  let g : Fin m ⊕ Unit → ℤ := Sum.elim x (fun _ => -2 * ∑ i, x i)
  let e : Fin m ⊕ Unit → ℤ := Sum.elim z (fun _ => 0)
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (fun j => |g j|)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin m ⊕ Unit)).Nonempty)
  let M : ℤ := |g p|
  have hM0 : 0 ≤ M := abs_nonneg _
  have hmax (j) : |g j| ≤ M := hp j (Finset.mem_univ j)
  have hx (i) : |(B.transpose *ᵥ z) i| ≤ M := hmax (Sum.inl i)
  have hM : 2 ≤ M := by
    by_contra hlt
    have hlt : M < 2 := lt_of_not_ge hlt
    apply hz
    apply hgap z (fun i => lt_of_le_of_lt (hx i) hlt)
    have hlast := lt_of_le_of_lt (hmax (Sum.inr ())) hlt
    change |-2 * ∑ i, (B.transpose *ᵥ z) i| < 2 at hlast
    simpa only [neg_mul, abs_neg] using hlast
  have he (j) : |e j| ≤ (H : ℤ) * M := by
    cases j with
    | inl i => exact hH z M hM0 hx i
    | inr j => simpa [e] using mul_nonneg (Int.natCast_nonneg H) hM0
  have hid (j) : t * g j = ((doubledRow B t).transpose *ᵥ z) j - e j := by
    cases j with
    | inl i => simp [g, e, x]
    | inr j => simp [g, e, x]; ring
  have ht0 : 0 ≤ t := le_trans (Int.natCast_nonneg H) ht
  have hbound : t * M ≤ |((doubledRow B t).transpose *ᵥ z) p| + (H : ℤ) * M := by
    calc
      t * M = |t * g p| := by rw [abs_mul, abs_of_nonneg ht0]
      _ = |((doubledRow B t).transpose *ᵥ z) p - e p| := by rw [hid]
      _ ≤ |((doubledRow B t).transpose *ᵥ z) p| + |e p| := abs_sub _ _
      _ ≤ _ := add_le_add_right (he p) _
  have hsmall := hu p
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hM)]

/-- All short relations on the cofactor normal vanish, not only the displayed rows. -/
theorem doubledNormal_gap (B : Matrix (Fin m) (Fin m) ℤ) (t q : ℤ)
    (hdiv : (krylov B (fun _ => 2)).det ∣ t)
    (hdet : (1 + t • B).det ≠ 0)
    (hrow : ∀ z : Fin m → ℤ,
      (∀ j, |((doubledRow B t).transpose *ᵥ z) j| < q) → z = 0)
    (u : Fin m ⊕ Unit → ℤ) (hu : ∀ j, |u j| < q)
    (hrel : (∑ j, doubledNormal B t j * u j) = 0) : u = 0 := by
  obtain ⟨z, rfl⟩ := doubledNormal_kernel B t hdiv hdet u hrel
  rw [hrow z hu, mulVec_zero]

end Erdos1Counterexample
