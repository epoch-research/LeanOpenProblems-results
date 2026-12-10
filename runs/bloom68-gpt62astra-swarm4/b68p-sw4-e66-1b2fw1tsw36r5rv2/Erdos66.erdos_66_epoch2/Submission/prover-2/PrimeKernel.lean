import FormalConjecturesUtil

/-!
# A coordinate bound for kernels of maps to `ZMod p`

The multiplication matrix of a nonzero element in a domain has nonzero
integer determinant. Its adjugate shows that this determinant, cast back into
the ring, is a multiple of the element. Thus every modulus killing the element
divides its determinant.

If `H = coordHeight b x` and `M = basisMulMax b`, every matrix entry has
absolute value at most `M * H`, so the absolute determinant is at most
`d! * (M * H)^d`. In `prime_kernel_bound` the uniform positive constant is
thus `d! * M^d`.
-/

namespace PrimeColor

variable {O : Type*} [CommRing O]

section Ring

variable {d : ℕ} (b : Module.Basis (Fin d) ℤ O)

/-- Evaluating `A * adjugate A = det A • 1` at the ring element `1` gives
an explicit multiple of `x` equal to the determinant. -/
theorem dvd_intCast_leftMulMatrix_det (x : O) :
    x ∣ ((Algebra.leftMulMatrix b x).det : O) := by
  let A := Algebra.leftMulMatrix b x
  have hA : A.toLin b b = Algebra.lmul ℤ O x := Matrix.toLin_toMatrix b b _
  refine ⟨A.adjugate.toLin b b 1, ?_⟩
  calc
    (A.det : O) = (Matrix.toLin b b (A.det • 1)) (1 : O) := by
      rw [map_smul, Matrix.toLin_one, LinearMap.smul_apply, LinearMap.id_apply,
        zsmul_eq_mul, mul_one]
    _ = x * A.adjugate.toLin b b 1 := by
      rw [← A.mul_adjugate, Matrix.toLin_mul_apply b b b, hA, Algebra.coe_lmul_eq_mul,
        LinearMap.mul_apply']

/-- No primality or domain assumption is needed for the divisibility. -/
theorem dvd_leftMulMatrix_det_of_map_eq_zero {p : ℕ} (f : O →+* ZMod p) {x : O}
    (hf : f x = 0) : (p : ℤ) ∣ (Algebra.leftMulMatrix b x).det := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simpa only [hf, zero_dvd_iff, map_intCast] using map_dvd f (dvd_intCast_leftMulMatrix_det b x)

/-- Sum of the absolute values of the integral coordinates. -/
noncomputable def coordHeight (x : O) : ℕ := ∑ i : Fin d, (b.repr x i).natAbs

/-- Maximum absolute structure constant: the largest absolute coordinate of
any product of two basis vectors. The finite supremum needs no `0 < d` premise. -/
noncomputable def basisMulMax : ℕ :=
  Finset.univ.sup fun t : Fin d × Fin d × Fin d ↦ (b.repr (b t.1 * b t.2.1) t.2.2).natAbs

theorem natAbs_repr_basis_mul_le (i j k : Fin d) :
    (b.repr (b i * b j) k).natAbs ≤ basisMulMax b := by
  unfold basisMulMax
  apply Finset.le_sup_of_le (Finset.mem_univ (i, j, k))
  exact le_rfl

/-- Bounding one row of the multiplication matrix bounds that coordinate
of the product by the row bound times the height of the input. -/
theorem natAbs_repr_mul_le_of_row_le (a x : O) (i : Fin d) {B : ℕ}
    (hB : ∀ j, (Algebra.leftMulMatrix b a i j).natAbs ≤ B) :
    (b.repr (a * x) i).natAbs ≤ B * coordHeight b x := by
  rw [← congrFun (Algebra.leftMulMatrix_mulVec_repr b a x) i]
  change (∑ j, Algebra.leftMulMatrix b a i j * b.repr x j).natAbs ≤ _
  calc
    _ ≤ ∑ j, (Algebra.leftMulMatrix b a i j * b.repr x j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ j, B * (b.repr x j).natAbs := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_right _ (hB j)
    _ = B * coordHeight b x := (Finset.mul_sum ..).symm

/-- Every entry of the multiplication matrix is bounded by `M * height(x)`
with `M` the maximum absolute basis multiplication coefficient. -/
theorem leftMulMatrix_entry_le (x : O) (i j : Fin d) :
    (Algebra.leftMulMatrix b x i j).natAbs ≤ basisMulMax b * coordHeight b x := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, mul_comm x (b j)]
  apply natAbs_repr_mul_le_of_row_le
  intro k
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  exact natAbs_repr_basis_mul_le b j k i

/-- In particular, multiplication by a fixed `a` costs only a constant factor
in coordinate height. -/
theorem coordHeight_mul_le (a x : O) :
    coordHeight b (a * x) ≤ (d * (basisMulMax b * coordHeight b a)) * coordHeight b x := by
  calc
    _ ≤ ∑ _i : Fin d, (basisMulMax b * coordHeight b a) * coordHeight b x :=
      Finset.sum_le_sum fun i _ ↦
        natAbs_repr_mul_le_of_row_le b a x i (leftMulMatrix_entry_le b a i)
    _ = _ := by simp [mul_assoc]

/-- The Leibniz bound: there are `d!` terms, each a product of `d` entries. -/
theorem natAbs_leftMulMatrix_det_le (x : O) :
    (Algebra.leftMulMatrix b x).det.natAbs ≤
      d.factorial * (basisMulMax b * coordHeight b x) ^ d := by
  have h (i j : Fin d) :
      |Algebra.leftMulMatrix b x i j| ≤ (↑(basisMulMax b * coordHeight b x) : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast leftMulMatrix_entry_le b x i j
  apply (Nat.cast_le (α := ℤ)).mp
  simpa only [AbsoluteValue.abs_apply, Int.natCast_natAbs, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow] using
    Matrix.det_le (A := Algebra.leftMulMatrix b x) (abv := AbsoluteValue.abs) h

end Ring

section Domain

variable [IsDomain O] {d : ℕ} (b : Module.Basis (Fin d) ℤ O)

/-- Left multiplication by a nonzero element of a domain is injective, so
its matrix in a finite integral basis has nonzero determinant. -/
theorem leftMulMatrix_det_ne_zero {x : O} (hx : x ≠ 0) :
    (Algebra.leftMulMatrix b x).det ≠ 0 := by
  have : Module.Free ℤ O := Module.Free.of_basis b
  have : Module.Finite ℤ O := Module.Finite.of_basis b
  rw [Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix]
  intro h
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
    (LinearMap.ker_eq_bot_of_injective (mul_right_injective₀ hx))

/-- The explicit height estimate holds for any modulus, without primality. -/
theorem modulus_le_of_map_eq_zero {p : ℕ} (f : O →+* ZMod p) {x : O}
    (hf : f x = 0) (hx : x ≠ 0) : p ≤ d.factorial * (basisMulMax b * coordHeight b x) ^ d := by
  calc
    p ≤ (Algebra.leftMulMatrix b x).det.natAbs :=
      Int.natAbs_le_of_dvd_ne_zero (dvd_leftMulMatrix_det_of_map_eq_zero b f hf)
        (leftMulMatrix_det_ne_zero b hx)
    _ ≤ _ := natAbs_leftMulMatrix_det_le b x

/-- A uniform prime-kernel bound for a fixed integral basis. -/
theorem prime_kernel_bound :
    ∃ C : ℕ, 0 < C ∧ ∀ p : ℕ, p.Prime → ∀ f : O →+* ZMod p, ∀ x : O,
      f x = 0 → x ≠ 0 → p ≤ C * (∑ i : Fin d, (b.repr x i).natAbs) ^ d := by
  -- The bound applied to the identity matrix shows the constant is positive.
  have hone := natAbs_leftMulMatrix_det_le b (1 : O)
  rw [map_one, Matrix.det_one, Int.natAbs_one, mul_pow, ← mul_assoc] at hone
  refine ⟨d.factorial * basisMulMax b ^ d, Nat.pos_of_mul_pos_right hone, ?_⟩
  intro p _hp f x hf hx
  simpa only [coordHeight, mul_pow, mul_assoc] using modulus_le_of_map_eq_zero b f hf hx

end Domain

end PrimeColor
