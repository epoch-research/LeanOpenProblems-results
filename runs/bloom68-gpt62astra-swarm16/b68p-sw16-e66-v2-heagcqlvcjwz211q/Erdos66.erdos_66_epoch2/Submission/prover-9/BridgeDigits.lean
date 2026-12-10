import FormalConjecturesUtil

/-!
# Finite signed-digit arithmetic

The least significant digit is at index `0`. An integer base and integer
coordinates allow linear combinations of digit vectors before imposing bounds.
-/

namespace Erdos66.Bridge

/-- Evaluate a finite, little-endian vector of integer digits at base `B`. -/
def evalDigits (B : ℤ) {n : ℕ} (v : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, B ^ (i : ℕ) * v i

theorem evalDigits_add (B : ℤ) {n : ℕ} (v w : Fin n → ℤ) :
    evalDigits B (fun i => v i + w i) = evalDigits B v + evalDigits B w := by
  simp only [evalDigits, mul_add, Finset.sum_add_distrib]

theorem evalDigits_sub (B : ℤ) {n : ℕ} (v w : Fin n → ℤ) :
    evalDigits B (fun i => v i - w i) = evalDigits B v - evalDigits B w := by
  simp only [evalDigits, mul_sub, Finset.sum_sub_distrib]

theorem evalDigits_smul (B c : ℤ) {n : ℕ} (v : Fin n → ℤ) :
    evalDigits B (fun i => c * v i) = c * evalDigits B v := by
  simp only [evalDigits, Finset.mul_sum, mul_left_comm]

/-- Peel off the lowest-order digit and shift the remaining digits down. -/
theorem evalDigits_succ (B : ℤ) {n : ℕ} (v : Fin (n + 1) → ℤ) :
    evalDigits B v = v 0 + B * evalDigits B (fun i : Fin n => v i.succ) := by
  simp [evalDigits, Fin.sum_univ_succ, pow_succ', Finset.mul_sum, mul_assoc]

theorem evalDigits_mod (B : ℤ) {n : ℕ} (v : Fin (n + 1) → ℤ) :
    evalDigits B v % B = v 0 % B := by
  rw [evalDigits_succ, Int.add_mul_emod_self_left]

/-- A signed digit vector with all digits of absolute value strictly below the
base cannot represent zero unless each digit is zero. -/
theorem evalDigits_eq_zero {B : ℤ} {n : ℕ} {v : Fin n → ℤ} (hB : 0 < B)
    (hv : ∀ i, |v i| < B) (hz : evalDigits B v = 0) : ∀ i, v i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    have hmod : v 0 % B = 0 := by rw [← evalDigits_mod, hz, Int.zero_emod]
    have h0 : v 0 = 0 := by
      by_contra hn
      exact (hv 0).not_ge (Int.le_abs_of_dvd hn (Int.dvd_of_emod_eq_zero hmod))
    have htail : evalDigits B (fun i : Fin n => v i.succ) = 0 := by
      rw [evalDigits_succ, h0, zero_add] at hz
      exact (mul_eq_zero.mp hz).resolve_left hB.ne'
    exact Fin.cases h0 (ih (fun i => hv i.succ) htail)

/-- Repeated Euclidean division gives an `n`-digit expansion of any integer
in `[0, B ^ n)`. Leading zeroes are allowed. -/
theorem exists_evalDigits {B x : ℤ} {n : ℕ} (hB : 2 ≤ B)
    (hx0 : 0 ≤ x) (hx : x < B ^ n) :
    ∃ v : Fin n → ℤ, (∀ i, 0 ≤ v i ∧ v i < B) ∧ evalDigits B v = x := by
  have hpos : 0 < B := by omega
  induction n generalizing x with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    rw [pow_zero] at hx
    have hx' : x = 0 := by omega
    simp [evalDigits, hx']
  | succ n ih =>
    have hq : x / B < B ^ n := (Int.ediv_lt_iff_lt_mul hpos).2 (by simpa [pow_succ] using hx)
    obtain ⟨u, hu, he⟩ := ih (Int.ediv_nonneg hx0 hpos.le) hq
    refine ⟨Fin.cons (x % B) u, ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_)
      · simpa only [Fin.cons_zero] using
          And.intro (Int.emod_nonneg x hpos.ne') (Int.emod_lt_of_pos x hpos)
      · simpa only [Fin.cons_succ] using hu i
    · rw [evalDigits_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ, he] using (Int.emod_add_mul_ediv x B)

/-- Evaluation is injective on vectors of ordinary digits: differencing two
such vectors gives signed digits of absolute value strictly less than `B`. -/
theorem evalDigits_unique {B : ℤ} {n : ℕ} {v w : Fin n → ℤ}
    (hv : ∀ i, 0 ≤ v i ∧ v i < B) (hw : ∀ i, 0 ≤ w i ∧ w i < B)
    (heq : evalDigits B v = evalDigits B w) : v = w := by
  have hd (i : Fin n) : |v i - w i| < B := by
    obtain ⟨hv0, hvB⟩ := hv i
    obtain ⟨hw0, hwB⟩ := hw i
    rw [abs_lt]
    omega
  have hz : evalDigits B (fun i => v i - w i) = 0 := by rw [evalDigits_sub, heq, sub_self]
  funext i
  exact sub_eq_zero.mp (evalDigits_eq_zero ((hv i).1.trans_lt (hv i).2) hd hz i)

/-- Existence and uniqueness in a single statement. -/
theorem existsUnique_evalDigits {B x : ℤ} {n : ℕ} (hB : 2 ≤ B)
    (hx0 : 0 ≤ x) (hx : x < B ^ n) :
    ∃! v : Fin n → ℤ, (∀ i, 0 ≤ v i ∧ v i < B) ∧ evalDigits B v = x := by
  obtain ⟨v, hv, he⟩ := exists_evalDigits hB hx0 hx
  exact ⟨v, ⟨hv, he⟩, fun _ hw => evalDigits_unique hw.1 hv (hw.2.trans he.symm)⟩

/-- When the coordinate sums are even, their halves are ordinary digits.
Thus an equality of midpoints after evaluation already holds digitwise. -/
theorem evalDigits_midpoint {B : ℤ} {n : ℕ} {v w r : Fin n → ℤ}
    (hv : ∀ i, 0 ≤ v i ∧ v i < B) (hw : ∀ i, 0 ≤ w i ∧ w i < B)
    (hr : ∀ i, 0 ≤ r i ∧ r i < B) (heven : ∀ i, Even (v i + w i))
    (heq : evalDigits B v + evalDigits B w = 2 * evalDigits B r) :
    ∀ i, v i + w i = 2 * r i := by
  let m : Fin n → ℤ := fun i => (v i + w i) / 2
  have hdouble (i : Fin n) : 2 * m i = v i + w i := Int.mul_ediv_cancel' (heven i).two_dvd
  have hm (i : Fin n) : 0 ≤ m i ∧ m i < B := by
    obtain ⟨hv0, hvB⟩ := hv i
    obtain ⟨hw0, hwB⟩ := hw i
    have := hdouble i
    omega
  have h : 2 * evalDigits B m = 2 * evalDigits B r := calc
    2 * evalDigits B m = evalDigits B (fun i => 2 * m i) := (evalDigits_smul B 2 m).symm
    _ = evalDigits B (fun i => v i + w i) := congrArg (evalDigits B) (funext hdouble)
    _ = 2 * evalDigits B r := (evalDigits_add B v w).trans heq
  have hmr : m = r := evalDigits_unique hm hr (by omega)
  intro i
  simpa only [hmr] using (hdouble i).symm

/-- The triangle inequality bounds evaluation by the digit bound times the
finite geometric sum. No restriction on `C` is needed, even when `n = 0`. -/
theorem abs_evalDigits_le_geom_sum {B C : ℤ} {n : ℕ} {v : Fin n → ℤ}
    (hB : 0 ≤ B) (hv : ∀ i, |v i| ≤ C) :
    |evalDigits B v| ≤ (∑ i : Fin n, B ^ (i : ℕ)) * C := calc
  |evalDigits B v| ≤ ∑ i : Fin n, |B ^ (i : ℕ) * v i| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ i : Fin n, B ^ (i : ℕ) * C := by
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_of_nonneg (pow_nonneg hB _)]
    exact mul_le_mul_of_nonneg_left (hv i) (pow_nonneg hB _)
  _ = (∑ i : Fin n, B ^ (i : ℕ)) * C := (Finset.sum_mul ..).symm

/-- The geometric bound in division-free form. -/
theorem sub_one_mul_abs_evalDigits_le {B C : ℤ} {n : ℕ} {v : Fin n → ℤ}
    (hB : 2 ≤ B) (hv : ∀ i, |v i| ≤ C) :
    (B - 1) * |evalDigits B v| ≤ C * (B ^ n - 1) := calc
  (B - 1) * |evalDigits B v| ≤ (B - 1) * ((∑ i : Fin n, B ^ (i : ℕ)) * C) :=
    mul_le_mul_of_nonneg_left (abs_evalDigits_le_geom_sum (by omega) hv) (by omega)
  _ = C * (B ^ n - 1) := by
    rw [← mul_assoc, Fin.sum_univ_eq_sum_range (fun i : ℕ => B ^ i) n, mul_geom_sum, mul_comm]

/-- The geometric bound, with integer division. -/
theorem abs_evalDigits_le {B C : ℤ} {n : ℕ} {v : Fin n → ℤ}
    (hB : 2 ≤ B) (hv : ∀ i, |v i| ≤ C) :
    |evalDigits B v| ≤ C * (B ^ n - 1) / (B - 1) := by
  apply (Int.le_ediv_iff_mul_le (by omega : 0 < B - 1)).2
  rw [mul_comm |evalDigits B v|]
  exact sub_one_mul_abs_evalDigits_le hB hv

end Erdos66.Bridge
