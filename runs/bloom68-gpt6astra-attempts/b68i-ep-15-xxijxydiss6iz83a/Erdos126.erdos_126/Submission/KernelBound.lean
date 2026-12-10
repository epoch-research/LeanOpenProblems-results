import Submission.KernelDefs

/-!
# A cubic bound for signed positive kernels

The diagonal-control hypothesis bounds every summand's diagonal by the largest
entry of the cancellation kernel. A positive semidefinite Z-matrix estimate then
bounds the unsigned kernel's quadratic form. An elementary column-square
argument, combined with the midpoint inequality, gives the constant `32`.

All arguments are finite sums over real numbers; no spectral theorem is used.
-/

open scoped BigOperators

namespace Erdos126Kernel

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Quadratic forms commute with finite sums of kernels. -/
theorem quad_sum (M : κ → ι → ι → ℝ) (x : ι → ℝ) :
    quad (fun i j => ∑ p, M p i j) x = ∑ p, quad (M p) x := by
  simp only [quad, Finset.mul_sum, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ p, x i * M p i j * x j) =
        ∑ i, ∑ p, ∑ j, x i * M p i j * x j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ j, x i * M p i j * x j := Finset.sum_comm

/-- A diagonal sign congruence acts by changing the signs of the vector. -/
theorem quad_signed (M : ι → ι → ℝ) (b : ι → Bool) (x : ι → ℝ) :
    quad (fun i j => sign (b i) * M i j * sign (b j)) x =
      quad M (fun i => sign (b i) * x i) := by
  unfold quad
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A positive semidefinite kernel with nonpositive off-diagonal entries is
bounded above, as a quadratic form, by twice its diagonal. The proof compares
`x` with its coordinatewise absolute value. -/
theorem quad_le_twice_diag_of_nonpos
    (Q : ι → ι → ℝ) (hpsd : ∀ x, 0 ≤ quad Q x)
    (hoff : ∀ i j, i ≠ j → Q i j ≤ 0) (x : ι → ℝ) :
    quad Q x ≤ 2 * ∑ i, Q i i * x i ^ 2 := by
  classical
  have hentry (i j : ι) :
      x i * Q i j * x j + |x i| * Q i j * |x j| ≤
        if i = j then 2 * (Q i i * x i ^ 2) else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [if_true]
      have heq : x i * Q i i * x i + |x i| * Q i i * |x i| =
          Q i i * (x i ^ 2 + |x i| ^ 2) := by ring
      rw [heq, sq_abs]
      exact le_of_eq (by ring)
    · rw [if_neg hij]
      have habs : 0 ≤ x i * x j + |x i| * |x j| := by
        have h := neg_abs_le (x i * x j)
        rw [abs_mul] at h
        linarith
      have hmul := mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) habs
      nlinarith only [hmul]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hentry i j))
  have htotal : quad Q x + quad Q (fun i => |x i|) ≤
      2 * ∑ i, Q i i * x i ^ 2 := by
    simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, ← Finset.mul_sum, quad] using hsum
  linarith [hpsd (fun i => |x i|)]

/-- The standard coordinate vector, available without a decidable-equality
assumption in theorem interfaces. -/
def basisVec (a : ι) : ι → ℝ := by
  classical
  exact fun i => if i = a then 1 else 0

/-- Evaluation on a coordinate vector extracts a diagonal entry. -/
theorem quad_basis (Q : ι → ι → ℝ) (a : ι) :
    quad Q (basisVec a) = Q a a := by
  classical
  simp [quad, basisVec, mul_ite, ite_mul]

/-- Scaling a vector scales its quadratic form by the square of the scalar. -/
theorem quad_smul (Q : ι → ι → ℝ) (t : ℝ) (x : ι → ℝ) :
    quad Q (fun i => t * x i) = t ^ 2 * quad Q x := by
  unfold quad
  simp_rw [show ∀ i j, (t * x i) * Q i j * (t * x j) =
    t ^ 2 * (x i * Q i j * x j) by intros; ring]
  simp only [← Finset.mul_sum]

/-- Expansion of a quadratic form on a difference; no symmetry is needed. -/
theorem quad_sub (Q : ι → ι → ℝ) (x y : ι → ℝ) :
    quad Q (fun i => x i - y i) =
      quad Q x - (∑ i, ∑ j, x i * Q i j * y j) -
        (∑ i, ∑ j, y i * Q i j * x j) + quad Q y := by
  simp only [quad, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Expansion against a coordinate vector for a symmetric kernel. -/
theorem quad_basis_sub (Q : ι → ι → ℝ) (hsymm : ∀ i j, Q i j = Q j i)
    (t : ℝ) (a : ι) (x : ι → ℝ) :
    quad Q (fun i => t * basisVec a i - x i) =
      t ^ 2 * Q a a - 2 * t * (∑ i, Q i a * x i) + quad Q x := by
  classical
  rw [quad_sub, quad_smul, quad_basis]
  have hleft : (∑ i, ∑ j, (t * basisVec a i) * Q i j * x j) =
      t * ∑ i, Q i a * x i := by
    simp [basisVec, mul_ite, ite_mul, Finset.sum_ite_irrel,
      Finset.mul_sum, hsymm a, mul_assoc]
  have hright : (∑ i, ∑ j, x i * Q i j * (t * basisVec a j)) =
      t * ∑ i, Q i a * x i := by
    simp [basisVec, mul_ite, Finset.mul_sum, mul_comm]
  rw [hleft, hright]
  ring

/-- A symmetric positive semidefinite kernel bounded above by `L` has
squared column norm at most `L` times the corresponding diagonal entry.
This follows by testing positivity on `L e_a - Q(·,a)`. -/
theorem sum_column_sq_le (Q : ι → ι → ℝ)
    (hsymm : ∀ i j, Q i j = Q j i) (hpsd : ∀ x, 0 ≤ quad Q x)
    (L : ℝ) (hL : 0 < L)
    (hupper : ∀ x, quad Q x ≤ L * ∑ i, x i ^ 2) (a : ι) :
    (∑ i, Q i a ^ 2) ≤ L * Q a a := by
  have hp := hpsd (fun i => L * basisVec a i - Q i a)
  rw [quad_basis_sub Q hsymm] at hp
  simp only [← pow_two] at hp
  have hu := hupper (fun i => Q i a)
  have hmul : L * (∑ i, Q i a ^ 2) ≤ L * (L * Q a a) := by
    nlinarith only [hp, hu]
  exact le_of_mul_le_mul_left hmul hL

namespace Family

variable (D : Family ι κ)

/-- The unsigned sum is symmetric. -/
theorem H_symm (i j : ι) : D.H i j = D.H j i := by
  unfold H
  exact Finset.sum_congr rfl (fun p _ => D.symm p i j)

/-- The signed sum is symmetric. -/
theorem G_symm (i j : ι) : D.G i j = D.G j i := by
  unfold G
  apply Finset.sum_congr rfl
  intro p _
  rw [D.symm p i j]
  ring

/-- The cancellation kernel is symmetric. -/
theorem C_symm (i j : ι) : D.C i j = D.C j i := by
  rw [C, C, D.H_symm i j, D.G_symm i j]

/-- A sign congruence leaves diagonal entries unchanged. -/
@[simp] theorem G_diag (i : ι) : D.G i i = D.H i i := by
  unfold G H
  apply Finset.sum_congr rfl
  intro p _
  calc
    sign (D.bit p i) * D.K p i i * sign (D.bit p i) =
        sign (D.bit p i) ^ 2 * D.K p i i := by ring
    _ = D.K p i i := by rw [sign_sq, one_mul]

/-- The cancellation kernel has zero diagonal. -/
@[simp] theorem C_diag (i : ι) : D.C i i = 0 := by
  simp [C]

/-- Only opposite-sign summands contribute to the cancellation kernel. -/
theorem C_eq_sum (i j : ι) :
    D.C i j = ∑ p, if D.bit p i = D.bit p j then 0 else D.K p i j := by
  unfold C H G
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  cases hi : D.bit p i <;> cases hj : D.bit p j <;> simp [sign]

/-- The unsigned kernel is entrywise nonnegative. -/
theorem H_nonneg (i j : ι) : 0 ≤ D.H i j :=
  Finset.sum_nonneg (fun p _ => D.nonneg p i j)

/-- The cancellation kernel is entrywise nonnegative. -/
theorem C_nonneg (i j : ι) : 0 ≤ D.C i j := by
  rw [D.C_eq_sum]
  exact Finset.sum_nonneg (fun p _ => by split_ifs <;> simp_all [D.nonneg])

/-- The cancellation kernel is dominated entrywise by the unsigned kernel. -/
theorem C_le_H (i j : ι) : D.C i j ≤ D.H i j := by
  rw [D.C_eq_sum, H]
  apply Finset.sum_le_sum
  intro p _
  split_ifs
  · exact D.nonneg p i j
  · exact le_rfl

/-- An opposite-sign summand is bounded by the cancellation kernel. -/
theorem K_le_C_of_bit_ne (p : κ) (i j : ι) (hbit : D.bit p i ≠ D.bit p j) :
    D.K p i j ≤ D.C i j := by
  rw [D.C_eq_sum]
  have h := Finset.single_le_sum
    (s := Finset.univ) (f := fun q => if D.bit q i = D.bit q j then 0 else D.K q i j)
    (fun q _ => by split_ifs <;> simp_all [D.nonneg]) (Finset.mem_univ p)
  simpa only [if_neg hbit] using h

/-- The quadratic form of the unsigned sum is the sum of the quadratic forms. -/
theorem quad_H (x : ι → ℝ) : quad D.H x = ∑ p, quad (D.K p) x :=
  quad_sum D.K x

/-- The quadratic form of the signed sum is a sum of nonnegative forms. -/
theorem quad_G (x : ι → ℝ) :
    quad D.G x = ∑ p, quad (D.K p) (fun i => sign (D.bit p i) * x i) := by
  unfold G
  rw [quad_sum]
  exact Finset.sum_congr rfl (fun p _ => quad_signed (D.K p) (D.bit p) x)

/-- The unsigned sum is positive semidefinite. -/
theorem H_psd (x : ι → ℝ) : 0 ≤ quad D.H x := by
  rw [D.quad_H]
  exact Finset.sum_nonneg (fun p _ => D.psd p x)

/-- The signed sum is positive semidefinite. -/
theorem G_psd (x : ι → ℝ) : 0 ≤ quad D.G x := by
  rw [D.quad_G]
  exact Finset.sum_nonneg (fun p _ => D.psd p _)

/-- Each signed summand is bounded by the whole signed quadratic form. -/
theorem quad_signed_le_G (p : κ) (x : ι → ℝ) :
    quad (fun i j => sign (D.bit p i) * D.K p i j * sign (D.bit p j)) x ≤
      quad D.G x := by
  rw [quad_signed, D.quad_G]
  exact Finset.single_le_sum
    (fun q _ => D.psd q (fun i => sign (D.bit q i) * x i)) (Finset.mem_univ p)

/-- Diagonal control turns any nonnegative entrywise bound on `C` into a
bound on every diagonal entry of every summand. -/
theorem K_diag_le (M : ℝ) (hM : 0 ≤ M) (hC : ∀ i j, D.C i j ≤ M)
    (p : κ) (i : ι) : D.K p i i ≤ M := by
  rcases D.diag_control p i with hzero | ⟨j, hbit, heq⟩
  · simpa only [hzero] using hM
  · rw [heq]
    exact (D.K_le_C_of_bit_ne p i j hbit).trans (hC i j)

/-- The diagonal of the unsigned sum is at most the number of summands times
an entrywise upper bound for `C`. -/
theorem H_diag_le (M : ℝ) (hM : 0 ≤ M) (hC : ∀ i j, D.C i j ≤ M)
    (i : ι) : D.H i i ≤ (Fintype.card κ : ℝ) * M := by
  calc
    D.H i i ≤ ∑ _p : κ, M :=
      Finset.sum_le_sum (fun p _ => D.K_diag_le M hM hC p i)
    _ = (Fintype.card κ : ℝ) * M := by simp

/-- The signed sum is bounded by twice its diagonal. -/
theorem quad_G_le_diag (hG : ∀ i j, i ≠ j → D.G i j ≤ 0) (x : ι → ℝ) :
    quad D.G x ≤ 2 * ∑ i, D.H i i * x i ^ 2 := by
  simpa only [D.G_diag] using
    quad_le_twice_diag_of_nonpos D.G D.G_psd hG x

/-- Undoing the sign congruence transfers the same diagonal bound to each
unsigned summand. -/
theorem quad_K_le_diag (hG : ∀ i j, i ≠ j → D.G i j ≤ 0)
    (p : κ) (x : ι → ℝ) :
    quad (D.K p) x ≤ 2 * ∑ i, D.H i i * x i ^ 2 := by
  let y : ι → ℝ := fun i => sign (D.bit p i) * x i
  have hundo :
      quad (fun i j => sign (D.bit p i) * D.K p i j * sign (D.bit p j)) y =
        quad (D.K p) x := by
    rw [quad_signed]
    simp only [y, ← mul_assoc, sign_mul_self, one_mul]
  have hbound := (D.quad_signed_le_G p y).trans (D.quad_G_le_diag hG y)
  rw [hundo] at hbound
  simpa only [y, mul_pow, sign_sq, one_mul] using hbound

/-- The unsigned sum is bounded by twice the number of summands times the
common diagonal. -/
theorem quad_H_le_diag (hG : ∀ i j, i ≠ j → D.G i j ≤ 0) (x : ι → ℝ) :
    quad D.H x ≤ 2 * (Fintype.card κ : ℝ) * ∑ i, D.H i i * x i ^ 2 := by
  rw [D.quad_H]
  calc
    (∑ p, quad (D.K p) x) ≤ ∑ _p : κ, 2 * ∑ i, D.H i i * x i ^ 2 :=
      Finset.sum_le_sum (fun p _ => D.quad_K_le_diag hG p x)
    _ = 2 * (Fintype.card κ : ℝ) * ∑ i, D.H i i * x i ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- An entrywise upper bound `M` for `C` gives the quadratic upper bound
`2 * s² * M` for `H`, where `s` is the number of summands. -/
theorem quad_H_le (hG : ∀ i j, i ≠ j → D.G i j ≤ 0)
    (M : ℝ) (hM : 0 ≤ M) (hC : ∀ i j, D.C i j ≤ M) (x : ι → ℝ) :
    quad D.H x ≤ (2 * (Fintype.card κ : ℝ) ^ 2 * M) * ∑ i, x i ^ 2 := by
  have hd : (∑ i, D.H i i * x i ^ 2) ≤
      ((Fintype.card κ : ℝ) * M) * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (D.H_diag_le M hM hC i) (sq_nonneg (x i)))
  calc
    quad D.H x ≤ 2 * (Fintype.card κ : ℝ) * ∑ i, D.H i i * x i ^ 2 :=
      D.quad_H_le_diag hG x
    _ ≤ 2 * (Fintype.card κ : ℝ) *
        (((Fintype.card κ : ℝ) * M) * ∑ i, x i ^ 2) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (2 * (Fintype.card κ : ℝ) ^ 2 * M) * ∑ i, x i ^ 2 := by ring

/-- The cancellation kernel's squared column norm is bounded by the
corresponding unsigned diagonal entry times `2 * s² * M`. -/
theorem C_column_sq_le (hG : ∀ i j, i ≠ j → D.G i j ≤ 0)
    (M : ℝ) (hM : 0 < M) (hC : ∀ i j, D.C i j ≤ M)
    (hcard : 0 < (Fintype.card κ : ℝ)) (a : ι) :
    (∑ i, D.C i a ^ 2) ≤ (2 * (Fintype.card κ : ℝ) ^ 2 * M) * D.H a a := by
  calc
    (∑ i, D.C i a ^ 2) ≤ ∑ i, D.H i a ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact (sq_le_sq₀ (D.C_nonneg i a) (D.H_nonneg i a)).mpr (D.C_le_H i a)
    _ ≤ (2 * (Fintype.card κ : ℝ) ^ 2 * M) * D.H a a :=
      sum_column_sq_le D.H D.H_symm D.H_psd _ (by positivity)
        (D.quad_H_le hG M hM.le hC) a

/-- A positive cancellation entry forces the family of summands to be nonempty. -/
theorem card_pos_of_C_pos (hpos : ∃ a b, 0 < D.C a b) :
    0 < (Fintype.card κ : ℝ) := by
  have hcard : 0 < Fintype.card κ := by
    by_contra h
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    obtain ⟨a, b, hab⟩ := hpos
    simp [D.C_eq_sum] at hab
  exact_mod_cast hcard

/-- A nonzero nonnegative cancellation kernel has a positive maximal entry. -/
theorem exists_pos_max_C (hpos : ∃ a b, 0 < D.C a b) :
    ∃ a b, 0 < D.C a b ∧ ∀ i j, D.C i j ≤ D.C a b := by
  classical
  obtain ⟨a₀, b₀, hpos⟩ := hpos
  obtain ⟨⟨a, b⟩, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (ι × ι)) (fun p : ι × ι => D.C p.1 p.2)
    ⟨(a₀, b₀), Finset.mem_univ _⟩
  have hC : ∀ i j, D.C i j ≤ D.C a b :=
    fun i j => hmax (i, j) (Finset.mem_univ _)
  exact ⟨a, b, hpos.trans_le (hC a₀ b₀), hC⟩

/-- The midpoint inequality makes any two columns see every index:
the sum of their squared norms is at least `card ι * C a b ^ 2 / 8`. -/
theorem card_mul_C_sq_le
    (hmid : ∀ i a b, D.C a b ≤ 2 * (D.C i a + D.C i b)) (a b : ι) :
    (Fintype.card ι : ℝ) * D.C a b ^ 2 ≤
      8 * ((∑ i, D.C i a ^ 2) + ∑ i, D.C i b ^ 2) := by
  have hentry (i : ι) : D.C a b ^ 2 ≤ 8 * (D.C i a ^ 2 + D.C i b ^ 2) := by
    have hm := hmid i a b
    have hs := (sq_le_sq₀ (D.C_nonneg a b) ((D.C_nonneg a b).trans hm)).mpr hm
    nlinarith only [hs, sq_nonneg (D.C i a - D.C i b)]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hentry i)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib] using hsum

/-- **Cubic signed-kernel bound.** Nonpositive off-diagonal entries of `G`,
the midpoint inequality for `C`, and one positive cancellation entry imply
`card ι ≤ 32 * (card κ)³`. No strict off-diagonal inequality or nonsingularity
assumption is required. -/
theorem card_le_32_mul_card_cube
    (hG : ∀ i j, i ≠ j → D.G i j ≤ 0)
    (hmid : ∀ i a b, D.C a b ≤ 2 * (D.C i a + D.C i b))
    (hpos : ∃ a b, 0 < D.C a b) :
    (Fintype.card ι : ℝ) ≤ 32 * (Fintype.card κ : ℝ) ^ 3 := by
  obtain ⟨a, b, hM, hC⟩ := D.exists_pos_max_C hpos
  let M : ℝ := D.C a b
  let s : ℝ := Fintype.card κ
  have hs : 0 < s := D.card_pos_of_C_pos hpos
  have hcol : ((∑ i, D.C i a ^ 2) + ∑ i, D.C i b ^ 2) ≤ 4 * s ^ 3 * M ^ 2 := by
    calc
      _ ≤ (2 * s ^ 2 * M) * D.H a a + (2 * s ^ 2 * M) * D.H b b :=
        add_le_add (D.C_column_sq_le hG M hM hC hs a)
          (D.C_column_sq_le hG M hM hC hs b)
      _ = (2 * s ^ 2 * M) * (D.H a a + D.H b b) := by ring
      _ ≤ (2 * s ^ 2 * M) * (2 * s * M) := by
        apply mul_le_mul_of_nonneg_left
        · have ha : D.H a a ≤ s * M := D.H_diag_le M hM.le hC a
          have hb : D.H b b ≤ s * M := D.H_diag_le M hM.le hC b
          linarith
        · positivity
      _ = 4 * s ^ 3 * M ^ 2 := by ring
  have htotal : (Fintype.card ι : ℝ) * M ^ 2 ≤ (32 * s ^ 3) * M ^ 2 := by
    calc
      _ ≤ 8 * ((∑ i, D.C i a ^ 2) + ∑ i, D.C i b ^ 2) :=
        D.card_mul_C_sq_le hmid a b
      _ ≤ 8 * (4 * s ^ 3 * M ^ 2) := mul_le_mul_of_nonneg_left hcol (by norm_num)
      _ = (32 * s ^ 3) * M ^ 2 := by ring
  exact le_of_mul_le_mul_right htotal (sq_pos_of_pos hM)

/-- Natural-number version of the cubic signed-kernel bound. -/
theorem card_le_32_mul_card_cube_nat
    (hG : ∀ i j, i ≠ j → D.G i j ≤ 0)
    (hmid : ∀ i a b, D.C a b ≤ 2 * (D.C i a + D.C i b))
    (hpos : ∃ a b, 0 < D.C a b) :
    Fintype.card ι ≤ 32 * Fintype.card κ ^ 3 := by
  exact_mod_cast D.card_le_32_mul_card_cube hG hmid hpos

end Family

end
end Erdos126Kernel
