import FormalConjecturesUtil

/-!
# Rigidity of null graphs in a split quadratic space

The derivative of a graph over one null summand of a hyperbolic splitting is
skew-symmetric exactly when its tangent space is totally null. In characteristic
zero and in local coordinates admitting commuting derivatives, the next jet of
such a graph is zero. Thus its slopes and its affine offset lie in the common
field of constants of the derivations. A second version is stated for an
orthogonal Jacobian in diagonal rather than hyperbolic coordinates.
-/

namespace Erdos1083.DifferentialRigidity

/-- A rank-three array symmetric in its first two and alternating in its last
two entries is zero. This is the index calculation behind both rigidity lemmas. -/
theorem zero_of_symm_skew {ι F : Type*} [Field F] [CharZero F]
    (A : ι → ι → ι → F)
    (hs : ∀ i j k, A i j k = A j i k)
    (ha : ∀ i j k, A i j k + A i k j = 0)
    (i j k : ι) : A i j k = 0 := by
  have hh : (2 : F) * A i j k = 0 := by
    linear_combination hs i j k + ha j i k - hs j k i - ha k j i + hs k i j + ha i k j
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

section Field

variable {k F ι : Type*} [CommRing k] [Field F] [CharZero F] [Algebra k F]
variable (D : ι → Derivation k F F)

/-- Commuting mixed partials of `Y` together with skew-symmetry of its Jacobian
force all second partials of `Y` to be zero. Only commutation on `Y` is needed. -/
theorem skewJacobian_second {Y : ι → F}
    (hcomm : ∀ i j a, D i (D j (Y a)) = D j (D i (Y a)))
    (hskew : ∀ i j, D i (Y j) + D j (Y i) = 0)
    (i j a : ι) : D i (D j (Y a)) = 0 := by
  apply zero_of_symm_skew (fun u v w => D u (D v (Y w))) hcomm _ i j a
  intro u v w
  simpa only [map_add, map_zero] using congrArg (D u) (hskew v w)

omit [CharZero F] in
/-- Write `x` for local coordinates (`Dᵢ xⱼ=δᵢⱼ`). If the derivatives of the
slopes of `Y` vanish, then the affine offset does too. The resulting coefficients
are exhibited as elements of `F` together with all their constant equations. -/
theorem affine_of_second_zero [Fintype ι] [DecidableEq ι] {x Y : ι → F}
    (hx : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hsecond : ∀ i j a, D i (D j (Y a)) = 0) :
    ∃ (U : Matrix ι ι F) (b : ι → F),
      (∀ i j a, D i (U j a) = 0) ∧ (∀ i a, D i (b a) = 0) ∧
      (∀ j a, U j a = D j (Y a)) ∧ ∀ a, Y a = b a + ∑ j, x j * U j a := by
  refine ⟨(fun j a => D j (Y a)), (fun a => Y a - ∑ j, x j * D j (Y a)), hsecond, ?_,
    fun _ _ => rfl, fun _ => (sub_add_cancel _ _).symm⟩
  intro i a
  simp [map_sum, hx, hsecond, smul_eq_mul, mul_ite]

/-- The graph over local coordinates with skew Jacobian is affine over the
constants. No order or positivity on `F` is needed. -/
theorem skewJacobian_affine [Fintype ι] [DecidableEq ι] {x Y : ι → F}
    (hx : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hcomm : ∀ i j a, D i (D j (Y a)) = D j (D i (Y a)))
    (hskew : ∀ i j, D i (Y j) + D j (Y i) = 0) :
    ∃ (U : Matrix ι ι F) (b : ι → F),
      (∀ i j a, D i (U j a) = 0) ∧ (∀ i a, D i (b a) = 0) ∧
      (∀ i j, U i j + U j i = 0) ∧ ∀ a, Y a = b a + ∑ j, x j * U j a := by
  obtain ⟨U, b, hU, hb, hUY, ha⟩ := affine_of_second_zero D hx (skewJacobian_second D hcomm hskew)
  exact ⟨U, b, hU, hb, fun i j => by simpa only [hUY] using hskew i j, ha⟩

omit [CharZero F] in
/-- Leibniz formula for the bilinear dot product, valid over a nonordered field. -/
theorem deriv_dot [Fintype ι] (δ : Derivation k F F) (x y : ι → F) :
    δ (x ⬝ᵥ y) = (fun a => δ (x a)) ⬝ᵥ y + x ⬝ᵥ (fun a => δ (y a)) := by
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

open Matrix in
/-- An orthogonal square matrix of first-order row covectors is constant as
soon as the row-index derivative symmetry for a Jacobian holds. -/
theorem orthogonalJacobian_constant [Fintype ι] [DecidableEq ι] (U : Matrix ι ι F)
    (hgram : U * U.transpose = 1)
    (hcomm : ∀ i j a, D i (U j a) = D j (U i a)) :
    ∀ i j a, D i (U j a) = 0 := by
  let A := fun i j a : ι => (fun v => D i (U j v)) ⬝ᵥ U a
  have hs : ∀ i j a, A i j a = A j i a := by
    intro i j a
    dsimp [A]
    simp_rw [hcomm i j]
  have ha : ∀ i j a, A i j a + A i a j = 0 := by
    intro i j a
    have he := congrArg (D i) (congrFun (congrFun hgram j) a)
    change D i (U j ⬝ᵥ U a) = D i ((1 : Matrix ι ι F) j a) at he
    simp only [deriv_dot, Matrix.one_apply] at he
    rw [dotProduct_comm (U j)] at he
    split at he <;> simpa only [Derivation.map_one_eq_zero, map_zero] using he
  have hinj := Matrix.mulVec_injective_of_isUnit <|
    (Matrix.isUnit_iff_isUnit_det U).mpr <| Matrix.isUnit_det_of_right_inverse hgram
  intro i j a
  have he : U *ᵥ (fun v => D i (U j v)) = 0 := by
    funext z
    change U z ⬝ᵥ (fun v => D i (U j v)) = 0
    rw [dotProduct_comm]
    exact zero_of_symm_skew A hs ha i j z
  rw [← Matrix.mulVec_zero U] at he
  exact congrFun (hinj he) a

end Field

end Erdos1083.DifferentialRigidity
