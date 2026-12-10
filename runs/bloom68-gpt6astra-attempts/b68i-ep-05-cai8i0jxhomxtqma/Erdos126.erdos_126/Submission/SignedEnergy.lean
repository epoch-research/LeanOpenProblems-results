import FormalConjecturesUtil

/-!
# A signed positive-semidefinite energy inequality

Let `T : P → I → I → ℝ` be a finite family of real matrices with nonnegative
quadratic forms. Suppose each matrix can be made entrywise nonnegative by
conjugating by a diagonal matrix of signs, and the sum of the matrices has
nonpositive off-diagonal entries. Then the sum of the negative parts of all
entries is at most `card P` times the trace of the sum.

The statements use only finite sums; symmetry of the matrices is not required.
They are independent of any arithmetic application or conjecture statement.
The main theorem is `SignedEnergy.sum_negPart_le_card_mul_trace`; its
`_of_signs` variant takes a chosen family of signs. The stronger estimate
`SignedEnergy.energy_bound_of_signs` retains the nonnegative total entry sum.
-/

namespace SignedEnergy

open scoped BigOperators

variable {I P : Type*} [Fintype I] [Fintype P]

/-- The quadratic form of a real matrix, without a symmetry assumption. -/
def qform (M : I → I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * x j * M i j

/-- Quadratic forms commute with finite sums of matrices. -/
lemma qform_sum (T : P → I → I → ℝ) (x : I → ℝ) :
    qform (fun i j => ∑ p, T p i j) x = ∑ p, qform (T p) x := by
  simp only [qform, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ p, ∑ j, x i * x j * T p i j :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

/-- Testing a nonnegative quadratic form on a coordinate vector gives
nonnegative diagonal entries. -/
lemma diagonal_nonneg (M : I → I → ℝ)
    (hpsd : ∀ x : I → ℝ, 0 ≤ qform M x) (i : I) : 0 ≤ M i i := by
  classical
  simpa [qform, ite_mul, mul_ite] using
    hpsd (fun j => if j = i then 1 else 0)

/-- A finite sum of nonnegative quadratic forms is nonnegative. -/
lemma qform_sum_nonneg (T : P → I → I → ℝ)
    (hpsd : ∀ p (x : I → ℝ), 0 ≤ qform (T p) x) (x : I → ℝ) :
    0 ≤ qform (fun i j => ∑ p, T p i j) x := by
  rw [qform_sum]
  exact Finset.sum_nonneg (fun p _ => hpsd p x)

/-- Each nonnegative quadratic form is bounded by the sum of the family. -/
lemma qform_le_sum (T : P → I → I → ℝ)
    (hpsd : ∀ p (x : I → ℝ), 0 ≤ qform (T p) x) (p : P) (x : I → ℝ) :
    qform (T p) x ≤ qform (fun i j => ∑ p, T p i j) x := by
  rw [qform_sum]
  exact Finset.single_le_sum (fun p _ => hpsd p x) (Finset.mem_univ p)

/-- A matrix with nonpositive off-diagonal entries has its quadratic form on
any sign vector bounded by twice its trace minus its total entry sum. -/
lemma qform_sign_le (M : I → I → ℝ) (σ : I → ℝ)
    (hsign : ∀ i, σ i = -1 ∨ σ i = 1)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) :
    qform M σ ≤ 2 * (∑ i, M i i) - ∑ i, ∑ j, M i j := by
  classical
  have hsquare (i : I) : σ i * σ i = 1 := by
    rcases hsign i with hi | hi <;> norm_num [hi]
  have hprod (i j : I) : -(1 : ℝ) ≤ σ i * σ j := by
    rcases hsign i with hi | hi <;>
      rcases hsign j with hj | hj <;> norm_num [hi, hj]
  have hentry (i j : I) :
      σ i * σ j * M i j ≤ (if i = j then 2 * M i i else 0) - M i j := by
    by_cases hij : i = j
    · subst j
      simp only [hsquare, one_mul, ite_true]
      linarith
    · simp only [if_neg hij, zero_sub]
      simpa using mul_le_mul_of_nonpos_right (hprod i j) (hoff i j hij)
  calc
    qform M σ ≤ ∑ i, ∑ j, ((if i = j then 2 * M i i else 0) - M i j) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j))
    _ = 2 * (∑ i, M i i) - ∑ i, ∑ j, M i j := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The absolute value is the original entry plus twice its negative part. -/
lemma abs_eq_self_add_twice_negPart (a : ℝ) :
    |a| = a + 2 * max (-a) 0 := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha, max_eq_right (neg_nonpos.mpr ha)]
    ring
  · have ha' : a ≤ 0 := le_of_lt (lt_of_not_ge ha)
    rw [abs_of_nonpos ha', max_eq_left (neg_nonneg.mpr ha')]
    ring

/-- The entrywise absolute mass equals the total entry sum plus twice the
negative energy. The order of summation matches the main energy estimate. -/
lemma sum_abs_eq_total_add_twice_negPart (T : P → I → I → ℝ) :
    (∑ p, ∑ i, ∑ j, |T p i j|) =
      (∑ i, ∑ j, ∑ p, T p i j) + 2 * (∑ p, ∑ i, ∑ j, max (-T p i j) 0) := by
  simp_rw [abs_eq_self_add_twice_negPart, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  simpa [qform] using (qform_sum T (fun _ => 1)).symm

/-- The strong signed-energy estimate. In addition to the negative energy,
the left side retains `(card P + 1)` times the total sum of entries. -/
theorem energy_bound_of_signs (T : P → I → I → ℝ) (σ : P → I → ℝ)
    (hpsd : ∀ p (x : I → ℝ), 0 ≤ ∑ i, ∑ j, x i * x j * T p i j)
    (hsign : ∀ p i, σ p i = -1 ∨ σ p i = 1)
    (habs : ∀ p i j, σ p i * σ p j * T p i j = |T p i j|)
    (hoff : ∀ i j, i ≠ j → ∑ p, T p i j ≤ 0) :
    2 * (∑ p, ∑ i, ∑ j, max (-T p i j) 0) +
        ((Fintype.card P : ℝ) + 1) * (∑ i, ∑ j, ∑ p, T p i j) ≤
      2 * (Fintype.card P : ℝ) * (∑ i, ∑ p, T p i i) := by
  let M : I → I → ℝ := fun i j => ∑ p, T p i j
  let τ : ℝ := ∑ i, ∑ j, M i j
  let d : ℝ := ∑ i, M i i
  have hbound (p : P) : (∑ i, ∑ j, |T p i j|) ≤ 2 * d - τ := by
    calc
      (∑ i, ∑ j, |T p i j|) = qform (T p) (σ p) := by
        simp only [qform, habs]
      _ ≤ qform M (σ p) := qform_le_sum T hpsd p (σ p)
      _ ≤ 2 * d - τ := qform_sign_le M (σ p) (hsign p) hoff
  have hsum : (∑ p, ∑ i, ∑ j, |T p i j|) ≤
      (Fintype.card P : ℝ) * (2 * d - τ) := by
    calc
      _ ≤ ∑ p : P, (2 * d - τ) := Finset.sum_le_sum (fun p _ => hbound p)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sum_abs_eq_total_add_twice_negPart] at hsum
  change (∑ i, ∑ j, ∑ p, T p i j) +
      2 * (∑ p, ∑ i, ∑ j, max (-T p i j) 0) ≤
      (Fintype.card P : ℝ) *
        (2 * (∑ i, ∑ p, T p i i) - (∑ i, ∑ j, ∑ p, T p i j)) at hsum
  nlinarith only [hsum]

/-- The sum of all negative parts is at most `card P` times the trace of
the sum, when a family of sign vectors is supplied explicitly. -/
theorem sum_negPart_le_card_mul_trace_of_signs
    (T : P → I → I → ℝ) (σ : P → I → ℝ)
    (hpsd : ∀ p (x : I → ℝ), 0 ≤ ∑ i, ∑ j, x i * x j * T p i j)
    (hsign : ∀ p i, σ p i = -1 ∨ σ p i = 1)
    (habs : ∀ p i j, σ p i * σ p j * T p i j = |T p i j|)
    (hoff : ∀ i j, i ≠ j → ∑ p, T p i j ≤ 0) :
    (∑ p, ∑ i, ∑ j, max (-T p i j) 0) ≤
      (Fintype.card P : ℝ) * (∑ i, ∑ p, T p i i) := by
  have henergy := energy_bound_of_signs T σ hpsd hsign habs hoff
  have htotal : 0 ≤ ∑ i, ∑ j, ∑ p, T p i j := by
    simpa [qform] using qform_sum_nonneg T hpsd (fun _ => 1)
  have hterm : 0 ≤ ((Fintype.card P : ℝ) + 1) * (∑ i, ∑ j, ∑ p, T p i j) :=
    mul_nonneg (by positivity) htotal
  nlinarith only [henergy, hterm]

/-- **Signed-PSD energy inequality.** Each matrix has a nonnegative quadratic
form and admits a sign vector that conjugates its entries to their absolute
values. If the sum has nonpositive off-diagonal entries, then the sum of the
negative parts of all entries is at most `card P` times the trace of the sum.

The index types may be empty, and no symmetry or arithmetic hypotheses are
needed. For finite sets one may use their subtypes as `I` and `P`. -/
theorem sum_negPart_le_card_mul_trace (T : P → I → I → ℝ)
    (hpsd : ∀ p (x : I → ℝ), 0 ≤ ∑ i, ∑ j, x i * x j * T p i j)
    (hsigns : ∀ p, ∃ σ : I → ℝ,
      (∀ i, σ i = -1 ∨ σ i = 1) ∧
      (∀ i j, σ i * σ j * T p i j = |T p i j|))
    (hoff : ∀ i j, i ≠ j → ∑ p, T p i j ≤ 0) :
    (∑ p, ∑ i, ∑ j, max (-T p i j) 0) ≤
      (Fintype.card P : ℝ) * (∑ i, ∑ p, T p i i) := by
  classical
  choose σ hsign habs using hsigns
  exact sum_negPart_le_card_mul_trace_of_signs T σ hpsd hsign habs hoff

end SignedEnergy
