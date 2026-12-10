import Submission.DenseRoots

/-!
# Parity mass on the signed root interval

The sum and the difference of the two signed residue masses are the ordinary
frequency `0` and `π` coefficients, respectively, each scaled by `2 * n`.
The center is zero and each positive root has **two** lifts in the interval.
-/

namespace Erdos773.Terminal

open Finset
open scoped BigOperators

noncomputable section

/-- Radian even atom evaluated at the positive root `i.val + 1`. -/
def atom {n : ℕ} (a b c : ℝ) (i : Fin n) : ℝ :=
  Real.cos (a * ((i.val : ℝ) + 1)^2 + c) * Real.cos (b * ((i.val : ℝ) + 1))

/-- Unsigned-root average, normalized by `n`, not the signed interval size. -/
def atomMean {n : ℕ} (f : Fin n → ℝ) (a b c : ℝ) : ℝ :=
  (∑ i, f i * atom a b c i) / (n : ℝ)

/-- Mass in one residue of the signed interval, including the (zero-weight) center. -/
def resSum {n : ℕ} (g : Fin n → ℝ) (r : ℤ) : ℝ :=
  ∑ x ∈ Icc (-(n : ℤ)) n with x % 2 = r, DenseRoots.evenExt g x

/-- Sum of the two same-parity products. The inputs may have either sign. -/
def parityScore {n : ℕ} (g h : Fin n → ℝ) : ℝ :=
  resSum g 0 * resSum h 0 + resSum g 1 * resSum h 1

private def root {n : ℕ} (i : Fin n) : ℤ := ((i.val + 1 : ℕ) : ℤ)

private theorem sum_signed (F : ℤ → ℝ) (n : ℕ) :
    ∑ x ∈ Icc (-(n : ℤ)) n, F x = F 0 + ∑ i : Fin n, (F (root i) + F (-root i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hI : Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (Icc (-(n : ℤ)) n)) := by
      ext x; simp; omega
    rw [hI, sum_insert (by simp; omega), sum_insert (by simp), ih, Fin.sum_univ_castSucc]
    dsimp [root, Fin.last]
    ac_rfl

private theorem resSum_twice {n : ℕ} (g : Fin n → ℝ) (r : ℤ) :
    resSum g r = 2 * ∑ i : Fin n, if root i % 2 = r then g i else 0 := by
  have hz : DenseRoots.evenExt g 0 = 0 := by simp [DenseRoots.evenExt]
  have hp (i : Fin n) : DenseRoots.evenExt g (root i) = g i := by
    have hr : (root i).natAbs = i.val + 1 := Int.natAbs_natCast _
    rw [DenseRoots.evenExt, dif_pos (by rw [hr]; omega)]
    congr 1
  have hm (i : Fin n) : DenseRoots.evenExt g (-root i) = g i := by
    simpa [DenseRoots.evenExt] using hp i
  have hmod (i : Fin n) : (-root i) % 2 = root i % 2 := by omega
  rw [resSum, sum_filter, sum_signed]
  simp only [hz, ite_self, zero_add, hp, hm, hmod, sum_add_distrib, two_mul]

@[simp] theorem atom_zero {n : ℕ} (i : Fin n) : atom 0 0 0 i = 1 := by simp [atom]

private theorem atom_pi {n : ℕ} (i : Fin n) :
    atom 0 Real.pi 0 i = if root i % 2 = 0 then 1 else -1 := by
  have he : Even (i.val + 1) ↔ root i % 2 = 0 := by rw [Nat.even_iff]; unfold root; omega
  simp only [atom, zero_mul, add_zero, Real.cos_zero, one_mul]
  rw [mul_comm, ← Nat.cast_add_one, Real.cos_nat_mul_pi, neg_one_pow_eq_ite]
  simp only [he]

private theorem scale_mean {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) (b : ℝ) :
    (n : ℝ) * atomMean g 0 b 0 = ∑ i, g i * atom 0 b 0 i := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact mul_div_cancel₀ _ h

/-- Total mass and alternating mass on the signed interval. Both coefficients
are normalized on `Fin n`, so the scale here is exactly `2 * n`. -/
theorem parity_frequencies {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    resSum g 0 + resSum g 1 = 2 * (n : ℝ) * atomMean g 0 0 0 ∧
    resSum g 0 - resSum g 1 = 2 * (n : ℝ) * atomMean g 0 Real.pi 0 := by
  simp only [resSum_twice, mul_assoc, scale_mean hn, ← mul_add, ← mul_sub,
    ← sum_add_distrib, ← sum_sub_distrib]
  constructor <;> apply congrArg (2 * ·) <;> apply sum_congr rfl <;> intro i _
  all_goals rcases Int.emod_two_eq_zero_or_one (root i) with hi | hi <;> simp [hi, atom_pi]

/-- The same-parity score in the basis of the two ordinary frequencies. -/
theorem parityScore_eq_atomMeans {n : ℕ} (hn : 0 < n) (g h : Fin n → ℝ) :
    parityScore g h = 2 * (n : ℝ)^2 * (atomMean g 0 0 0 * atomMean h 0 0 0 +
      atomMean g 0 Real.pi 0 * atomMean h 0 Real.pi 0) := by
  obtain ⟨hg₀, hgπ⟩ := parity_frequencies hn g
  obtain ⟨hh₀, hhπ⟩ := parity_frequencies hn h
  calc
    parityScore g h = ((resSum g 0 + resSum g 1) * (resSum h 0 + resSum h 1) +
        (resSum g 0 - resSum g 1) * (resSum h 0 - resSum h 1)) / 2 := by unfold parityScore; ring
    _ = _ := by rw [hg₀, hh₀, hgπ, hhπ]; ring

/-- The zero modes `x,y` both approximate the positive mean `m`. For the
signed alternating modes `p,q`, proximity to a common value `s` bounds
`(p-q)^2`, so `4*p*q = (p+q)^2 - (p-q)^2` cannot be very negative. -/
private theorem coeff_lower {m s x y p q : ℝ} (hm : 0 ≤ m)
    (hx : |m - x| ≤ m / 100) (hy : |m - y| ≤ m / 100)
    (hp : |s - p| ≤ m / 100) (hq : |s - q| ≤ m / 100) :
    m^2 ≤ 2 * (x*y + p*q) := by
  have hx' : m - m/100 ≤ x := by linarith [(abs_le.mp hx).2]
  have hy' : m - m/100 ≤ y := by linarith [(abs_le.mp hy).2]
  have hxy := mul_le_mul hx' hy' (by linarith) (by linarith)
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
  obtain ⟨hq₁, hq₂⟩ := abs_le.mp hq
  have hdiff := mul_nonneg (show 0 ≤ m/50 + (p-q) by linarith)
                           (show 0 ≤ m/50 - (p-q) by linarith)
  nlinarith only [hxy, hdiff, sq_nonneg (p+q), sq_nonneg m]

/-- The pointwise lower bound uses just the two ordinary frequencies.
In fact no sign assumption on any of the words is needed here. -/
theorem parityScore_lower_two_freq {n : ℕ} (hn : 0 < n) (f g h : Fin n → ℝ)
    (A : ℝ) (hA : 0 < A) (hmean : atomMean f 0 0 0 = 1 / A)
    (hg₀ : |atomMean f 0 0 0 - atomMean g 0 0 0| ≤ 1 / (100 * A))
    (hgπ : |atomMean f 0 Real.pi 0 - atomMean g 0 Real.pi 0| ≤ 1 / (100 * A))
    (hh₀ : |atomMean f 0 0 0 - atomMean h 0 0 0| ≤ 1 / (100 * A))
    (hhπ : |atomMean f 0 Real.pi 0 - atomMean h 0 Real.pi 0| ≤ 1 / (100 * A)) :
    ((n : ℝ) / A)^2 ≤ parityScore g h := by
  have hε : 1 / (100 * A) = (1 / A) / 100 := by rw [div_div, mul_comm A]
  rw [hε, hmean] at hg₀ hh₀
  rw [hε] at hgπ hhπ
  have hcoeff := coeff_lower (one_div_pos.mpr hA).le hg₀ hh₀ hgπ hhπ
  rw [parityScore_eq_atomMeans hn, div_eq_mul_one_div (n : ℝ) A, mul_pow,
    mul_comm 2 ((n : ℝ)^2), mul_assoc]
  exact mul_le_mul_of_nonneg_left hcoeff (sq_nonneg _)

-- Keep `hf` as a named hypothesis for the nonnegative-word interface.
set_option linter.unusedVariables false in
/-- All-atom interface for two models of the same nonnegative word.
No parity balance and no pointwise sign condition on the models are required. -/
theorem parityScore_lower {n : ℕ} (hn : 0 < n) (f g h : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (A : ℝ) (hA : 0 < A) (hmean : atomMean f 0 0 0 = 1 / A)
    (hg : ∀ a b c : ℝ, |atomMean f a b c - atomMean g a b c| ≤ 1 / (100 * A))
    (hh : ∀ a b c : ℝ, |atomMean f a b c - atomMean h a b c| ≤ 1 / (100 * A)) :
    ((n : ℝ) / A)^2 ≤ parityScore g h :=
  parityScore_lower_two_freq hn f g h A hA hmean
    (hg 0 0 0) (hg 0 Real.pi 0) (hh 0 0 0) (hh 0 Real.pi 0)

end

end Erdos773.Terminal
