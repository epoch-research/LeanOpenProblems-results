import Submission.CancellationCore
import Submission.Valuation
import Submission.UltrametricGram
import Submission.SupportLog

/-!
# The polynomial bound for positive supported sets

The raw valuation kernel is guarded on the diagonal, completed by its row
maxima, and signed using the single vertex sign supplied by `Valuation`.
The supported logarithm identities identify the cancellation matrix and give
its uniform diagonal budget.  The finite quadratic-form estimate then bounds
the number of positive, distinct labels in terms of their pair-sum support.
-/

open scoped BigOperators

namespace E126Bound

open E126Independent (q)
open E126Ultrametric

lemma delta_cast_real (p a b : ℕ) :
    (E126Valuation.delta p a b : ℝ) = E126Support.realDelta p a b := by
  simp [E126Valuation.delta, E126Support.realDelta]

lemma mag_cast_real (p a b : ℕ) :
    (E126Valuation.mag p a b : ℝ) = |E126Support.realDelta p a b| := by
  rw [E126Valuation.mag_cast_real, delta_cast_real]

lemma signed_mag_eq_realDelta {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    E126Valuation.epsilon p a * E126Valuation.epsilon p b *
      (E126Valuation.mag p a b : ℝ) = E126Support.realDelta p a b := by
  rw [E126Valuation.mag_cast_real, E126Valuation.abs_delta_eq hp ha hb hab]
  calc
    E126Valuation.epsilon p a * E126Valuation.epsilon p b *
        (E126Valuation.epsilon p a * E126Valuation.epsilon p b *
          (E126Valuation.delta p a b : ℝ)) =
        E126Valuation.epsilon p a ^ 2 * E126Valuation.epsilon p b ^ 2 *
          (E126Valuation.delta p a b : ℝ) := by ring
    _ = E126Support.realDelta p a b := by
      rw [E126Valuation.epsilon_sq, E126Valuation.epsilon_sq, one_mul, one_mul,
        delta_cast_real]

section FiniteLabels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unsigned local kernel has an artificial zero diagonal. -/
def localMagnitude (a : ι → ℕ) (p : ℕ) (i j : ι) : ℕ :=
  if i = j then 0 else E126Valuation.mag p (a i) (a j)

/-- The logarithmically weighted signed row-maximum completion. -/
noncomputable def localMatrix (a : ι → ℕ) (p : ℕ) (i j : ι) : ℝ :=
  Real.log (p : ℝ) * signedCompletion (localMagnitude a p)
    (fun k => E126Valuation.epsilon p (a k)) i j

/-- The cancellation height, with its prescribed zero diagonal. -/
noncomputable def cancellationMatrix (a : ι → ℕ) (i j : ι) : ℝ :=
  if i = j then 0 else E126Support.C (a i) (a j)

omit [Fintype ι] in
lemma localMagnitude_symm (a : ι → ℕ) (p : ℕ) (i j : ι) :
    localMagnitude a p i j = localMagnitude a p j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp only [localMagnitude, if_neg hij, if_neg (Ne.symm hij), E126Valuation.mag_symm]

omit [Fintype ι] in
@[simp] lemma localMagnitude_diag (a : ι → ℕ) (p : ℕ) (i : ι) :
    localMagnitude a p i i = 0 := if_pos rfl

omit [Fintype ι] in
lemma localMagnitude_ultrametric (a : ι → ℕ) (ha : ∀ i, 0 < a i)
    (hinj : Function.Injective a) {p : ℕ} (hp : p.Prime)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
    min (localMagnitude a p i k) (localMagnitude a p k j) ≤
      localMagnitude a p i j := by
  simp only [localMagnitude, if_neg hij, if_neg hik, if_neg hkj]
  exact E126Valuation.mag_ultrametric hp (ha i) (ha j) (ha k)
    (hinj.ne hij) (hinj.ne hik) (hinj.ne hkj.symm)

lemma localMatrix_psd (a : ι → ℕ) (ha : ∀ i, 0 < a i)
    (hinj : Function.Injective a) {p : ℕ} (hp : p.Prime) (x : ι → ℝ) :
    0 ≤ q (localMatrix a p) x :=
  weighted_signedCompletion_psd (localMagnitude a p) (localMagnitude_symm a p)
    (localMagnitude_diag a p) (localMagnitude_ultrametric a ha hinj hp)
    (fun i => E126Valuation.epsilon p (a i)) (Real.log (p : ℝ))
    (Real.log_natCast_nonneg p) x

lemma localMatrix_sign_identity (a : ι → ℕ) (p : ℕ) (i j : ι) :
    |localMatrix a p i j| = E126Valuation.epsilon p (a i) *
      E126Valuation.epsilon p (a j) * localMatrix a p i j := by
  rw [localMatrix, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p),
    signedCompletion_sign_identity _ _ (fun k => E126Valuation.epsilon_sq p (a k))]
  ring

lemma localMatrix_offdiag (a : ι → ℕ) (ha : ∀ i, 0 < a i)
    (hinj : Function.Injective a) {p : ℕ} (hp : p.Prime)
    (i j : ι) (hij : i ≠ j) :
    localMatrix a p i j = Real.log (p : ℝ) * E126Support.realDelta p (a i) (a j) := by
  rw [localMatrix, signedCompletion_offdiag _ _ i j hij, localMagnitude, if_neg hij,
    signed_mag_eq_realDelta hp (ha i) (ha j) (hinj.ne hij)]

lemma localMatrix_diag (a : ι → ℕ) (p : ℕ) (i : ι) :
    localMatrix a p i i = Real.log (p : ℝ) * (rowMax (localMagnitude a p) i : ℝ) := by
  rw [localMatrix,
    signedCompletion_diag _ _ (fun k => E126Valuation.epsilon_sq p (a k))]

lemma localMatrix_diag_nonneg (a : ι → ℕ) (p : ℕ) (i : ι) :
    0 ≤ localMatrix a p i i := by
  rw [localMatrix_diag]
  exact mul_nonneg (Real.log_natCast_nonneg p) (rowMax_nonneg _ _)

omit [Fintype ι] in
@[simp] lemma cancellationMatrix_diag (a : ι → ℕ) (i : ι) :
    cancellationMatrix a i i = 0 := if_pos rfl

omit [Fintype ι] in
lemma cancellationMatrix_offdiag (a : ι → ℕ) (i j : ι) (hij : i ≠ j) :
    cancellationMatrix a i j = E126Support.C (a i) (a j) := if_neg hij

omit [Fintype ι] in
lemma cancellationMatrix_symm (a : ι → ℕ) (i j : ι) :
    cancellationMatrix a i j = cancellationMatrix a j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp only [cancellationMatrix, if_neg hij, if_neg (Ne.symm hij), E126Support.C_symm]

omit [Fintype ι] in
lemma cancellationMatrix_nonneg (a : ι → ℕ) (i j : ι) :
    0 ≤ cancellationMatrix a i j := by
  by_cases hij : i = j
  · simp [cancellationMatrix, hij]
  · exact (cancellationMatrix_offdiag a i j hij).symm ▸ E126Support.C_nonneg _ _

omit [Fintype ι] in
lemma cancellationMatrix_pos (a : ι → ℕ) (ha : ∀ i, 0 < a i)
    (hinj : Function.Injective a) (i j : ι) (hij : i ≠ j) :
    0 < cancellationMatrix a i j := by
  rw [cancellationMatrix_offdiag a i j hij]
  exact E126Support.C_pos (ha i) (ha j) (hinj.ne hij)

/-- The cancellation matrix is the negative part of the signed family. -/
lemma cancellationMatrix_eq (a : ι → ℕ) (S : Finset ℕ)
    (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (hprime : ∀ p ∈ S, p.Prime)
    (hsupport : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S) (i j : ι) :
    cancellationMatrix a i j =
      ((∑ p : S, |localMatrix a p i j|) - ∑ p : S, localMatrix a p i j) / 2 := by
  by_cases hij : i = j
  · subst j
    simp only [cancellationMatrix_diag,
      abs_of_nonneg (localMatrix_diag_nonneg a _ i), sub_self, zero_div]
  · rw [cancellationMatrix_offdiag a i j hij]
    symm
    simp_rw [localMatrix_offdiag a ha hinj (hprime _ (Subtype.property _)) i j hij]
    rw [Finset.sum_coe_sort S (fun p => |Real.log (p : ℝ) *
      E126Support.realDelta p (a i) (a j)|),
      Finset.sum_coe_sort S (fun p => Real.log (p : ℝ) *
        E126Support.realDelta p (a i) (a j))]
    exact E126Support.sum_abs_sub_sum_div_two_eq_C (hinj.ne hij) (hsupport i j hij)

lemma localMatrix_sum_neg (a : ι → ℕ) (S : Finset ℕ)
    (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (hprime : ∀ p ∈ S, p.Prime)
    (hsupport : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S)
    (i j : ι) (hij : i ≠ j) :
    (∑ p : S, localMatrix a p i j) < 0 := by
  simp_rw [localMatrix_offdiag a ha hinj (hprime _ (Subtype.property _)) i j hij]
  rw [Finset.sum_coe_sort S (fun p => Real.log (p : ℝ) *
    E126Support.realDelta p (a i) (a j))]
  exact E126Support.sum_weight_neg (ha i) (ha j) (hinj.ne hij) (hsupport i j hij)

/-- The supported pointwise estimate controls each prime's completed diagonal. -/
lemma localMatrix_diag_le (a : ι → ℕ) (S : Finset ℕ)
    (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (hprime : ∀ p ∈ S, p.Prime)
    (hsupport : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S)
    (R : ℝ) (hR : 0 ≤ R) (hmax : ∀ i j, cancellationMatrix a i j ≤ R)
    {p : ℕ} (hp : p ∈ S) (i : ι) : localMatrix a p i i ≤ R := by
  have hlog : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (hprime p hp).one_lt)
  have hrow (j : ι) : (localMagnitude a p i j : ℝ) ≤ R / Real.log (p : ℝ) := by
    by_cases hij : i = j
    · simp only [localMagnitude, if_pos hij, Nat.cast_zero]
      exact div_nonneg hR hlog.le
    · apply (le_div_iff₀ hlog).mpr
      rw [localMagnitude, if_neg hij, mag_cast_real, mul_comm]
      exact (E126Support.log_mul_abs_realDelta_le_C (ha i) (ha j) (hinj.ne hij)
        (hsupport i j hij) hp).trans
        (by simpa only [cancellationMatrix, if_neg hij] using hmax i j)
  have hb := rowMax_le (localMagnitude a p) i (div_nonneg hR hlog.le) hrow
  rw [localMatrix_diag]
  simpa only [mul_comm] using (le_div_iff₀ hlog).mp hb

/-- The uniform quadratic budget has exactly the square of the support size. -/
theorem cancellation_q_bound (a : ι → ℕ) (S : Finset ℕ)
    (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (hprime : ∀ p ∈ S, p.Prime)
    (hsupport : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S)
    (R : ℝ) (hR : 0 ≤ R) (hmax : ∀ i j, cancellationMatrix a i j ≤ R)
    (x : ι → ℝ) :
    q (cancellationMatrix a) x ≤ (S.card : ℝ) ^ 2 * R * ∑ i, x i ^ 2 := by
  have hdiag (i : ι) :
      (∑ p : S, localMatrix a p i i) ≤ (Fintype.card S : ℝ) * R := by
    calc
      (∑ p : S, localMatrix a p i i) ≤ ∑ _p : S, R :=
        Finset.sum_le_sum (fun p _ =>
          localMatrix_diag_le a S ha hinj hprime hsupport R hR hmax p.property i)
      _ = (Fintype.card S : ℝ) * R := by simp
  have hb := E126Independent.signed_family_q_bound_uniform
    (fun p : S => localMatrix a p) (fun p : S => fun i => E126Valuation.epsilon p (a i)) R
    (fun p x => localMatrix_psd a ha hinj (hprime p p.property) x)
    (fun p i => E126Valuation.epsilon_sq p (a i))
    (fun p i j => localMatrix_sign_identity a p i j)
    (fun i j hij => (localMatrix_sum_neg a S ha hinj hprime hsupport i j hij).le)
    hdiag x
  have hC : (fun i j =>
      ((∑ p : S, |localMatrix a p i j|) - ∑ p : S, localMatrix a p i j) / 2) =
      cancellationMatrix a := by
    funext i j
    exact (cancellationMatrix_eq a S ha hinj hprime hsupport i j).symm
  rw [hC] at hb
  simpa only [Fintype.card_coe] using hb

/-- The stronger bound for at least two positive, injectively labeled vertices. -/
theorem positive_labels_card_add_six_le (a : ι → ℕ) (S : Finset ℕ)
    (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (hprime : ∀ p ∈ S, p.Prime)
    (hsupport : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S)
    (hcard : 2 ≤ Fintype.card ι) :
    Fintype.card ι + 6 ≤ 8 * S.card ^ 4 := by
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  obtain ⟨⟨u, v⟩, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (ι × ι)) (fun ij => cancellationMatrix a ij.1 ij.2)
    ⟨(i₀, j₀), Finset.mem_univ _⟩
  let R := cancellationMatrix a u v
  have hmax' (i j : ι) : cancellationMatrix a i j ≤ R :=
    hmax (i, j) (Finset.mem_univ _)
  have hR : 0 < R :=
    (cancellationMatrix_pos a ha hinj i₀ j₀ hij₀).trans_le (hmax' i₀ j₀)
  have huv : u ≠ v := by
    intro h
    have : R = 0 := by simp [R, h]
    linarith
  have hs : 1 ≤ S.card := by
    by_contra hs
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hneg := E126Support.sum_weight_neg (ha u) (ha v) (hinj.ne huv) (hsupport u v huv)
    simp [hS] at hneg
  have hsreal : (1 : ℝ) ≤ S.card := by exact_mod_cast hs
  have hm : (1 : ℝ) ≤ (S.card : ℝ) ^ 2 := by nlinarith
  have htri (k : ι) (hku : k ≠ u) (hkv : k ≠ v) :
      R ≤ 2 * (cancellationMatrix a k u + cancellationMatrix a k v) := by
    dsimp only [R]
    rw [cancellationMatrix_offdiag a u v huv, cancellationMatrix_offdiag a k u hku,
      cancellationMatrix_offdiag a k v hkv]
    have ht := E126Support.C_triangle_right (ha u) (ha v) (ha k)
      (hinj.ne hku.symm) (hinj.ne hkv.symm)
    simpa only [E126Support.C_symm (a u) (a k), E126Support.C_symm (a v) (a k)] using ht
  have hb := E126Independent.card_le_of_q_budget (cancellationMatrix a) u v huv R
    ((S.card : ℝ) ^ 2) hR hm (cancellationMatrix_symm a) (cancellationMatrix_nonneg a)
    (cancellationMatrix_diag a) rfl htri
    (cancellation_q_bound a S ha hinj hprime hsupport R hR.le hmax')
  have hfinal : (Fintype.card ι : ℝ) + 6 ≤ 8 * (S.card : ℝ) ^ 4 := by nlinarith
  exact_mod_cast hfinal

end FiniteLabels

/-- A uniform polynomial bound, including the empty and singleton cases. -/
theorem positive_card_bound (A S : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a) (hprime : ∀ p ∈ S, p.Prime)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    A.card ≤ 8 * S.card ^ 4 + 1 := by
  classical
  by_cases hcard : 2 ≤ A.card
  · have h := positive_labels_card_add_six_le (fun a : A => (a : ℕ)) S
      (fun a => hA a a.property) Subtype.val_injective hprime
      (fun a b hab => hsupport a a.property b b.property (Subtype.val_injective.ne hab))
      (by simpa only [Fintype.card_coe] using hcard)
    simp only [Fintype.card_coe] at h
    omega
  · omega

end E126Bound
