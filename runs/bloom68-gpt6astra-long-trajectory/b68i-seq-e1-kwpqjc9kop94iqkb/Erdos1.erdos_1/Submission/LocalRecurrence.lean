import Submission.Basic

/-! Integer recurrence and elimination for the two-dimensional local construction. -/

open scoped BigOperators

namespace Erdos1Disproof.Local

abbrev Plane := Fin 2 → ℤ

/-- The two independent initial labels, followed by the monic recurrence. -/
def a : ℕ → Plane
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | n + 2 => a (n + 1) + (4 : ℤ) • a n

@[simp] theorem a_zero : a 0 = ![1, 0] := rfl
@[simp] theorem a_one : a 1 = ![0, 1] := rfl
@[simp] theorem a_rec (n : ℕ) : a (n + 2) = a (n + 1) + (4 : ℤ) • a n := rfl

/-- The preceding label, with the zero vector before the first pair. -/
def prev : ℕ → Plane
  | 0 => 0
  | n + 1 => a n

@[simp] theorem prev_zero : prev 0 = 0 := rfl
@[simp] theorem prev_succ (n : ℕ) : prev (n + 1) = a n := rfl

def eps (n : ℕ) : ℤ := (-1) ^ n

@[simp] theorem eps_zero : eps 0 = 1 := rfl
@[simp] theorem eps_succ (n : ℕ) : eps (n + 1) = -eps n := by
  simp [eps, pow_succ]

@[simp] theorem eps_sq (n : ℕ) : eps n * eps n = 1 := by
  rw [eps, ← mul_pow]
  norm_num

@[simp] theorem abs_eps (n : ℕ) : |eps n| = 1 := by simp [eps, abs_pow]

theorem eps_cases (n : ℕ) : eps n = 1 ∨ eps n = -1 := by
  have h := abs_eps n
  rcases le_total 0 (eps n) with hp | hn
  · rw [abs_of_nonneg hp] at h
    exact Or.inl h
  · rw [abs_of_nonpos hn] at h
    exact Or.inr (by omega)

/-- Raw sum of the physical pairs, before imposing the period lattice. -/
def raw (r : ℕ) (p q : ℕ → ℤ) : Plane :=
  ∑ i ∈ Finset.range r, ((p i - q i) • a i - (2 * q i) • prev i)

/-- Moving each second-coordinate contribution to the preceding coefficient. -/
theorem raw_coefficients (n : ℕ) (p q : ℕ → ℤ) :
    raw (n + 1) p q =
      (∑ i ∈ Finset.range (n + 1), (p i - q i - 2 * q (i + 1)) • a i) +
        (2 * q (n + 1)) • a n := by
  induction n with
  | zero =>
    ext j
    fin_cases j <;> simp [raw]
  | succ n ih =>
    have hh : raw (n + 1 + 1) p q = raw (n + 1) p q +
        ((p (n + 1) - q (n + 1)) • a (n + 1) - (2 * q (n + 1)) • a n) := by
      simp only [raw, Finset.sum_range_succ, prev_succ]
    rw [hh, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Top-down monic elimination. No division or rational carries are used.
The independent initial labels force the last two residual coefficients. -/
theorem integer_carries (n : ℕ) (v : ℕ → ℤ) (M N K : ℤ)
    (hv : (∑ i ∈ Finset.range (n + 1), v i • a i) =
      M • a n + N • a (n + 1) + K • a 0) :
    ∃ c : ℕ → ℤ, c 0 = -K ∧ c 1 = 0 ∧ c (n + 1) = N ∧
      (∀ i < n, v i = 4 * c (i + 2) + c (i + 1) - c i) ∧
      v n = M + N - c n := by
  induction n generalizing M N with
  | zero =>
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp [Pi.add_apply] at h0 h1
    refine ⟨fun i => if i = 0 then -K else 0, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp; omega
    · intro i hi; omega
    · simp; omega
  | succ n ih =>
    have hred : (∑ i ∈ Finset.range (n + 1), v i • a i) =
        (4 * N) • a n + (M + N - v (n + 1)) • a (n + 1) + K • a 0 := by
      rw [Finset.sum_range_succ, a_rec] at hv
      ext j
      have hj := congrFun hv j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    obtain ⟨c, hc0, hc1, hcn, hc, hlast⟩ := ih (4 * N) (M + N - v (n + 1)) hred
    let c' : ℕ → ℤ := fun i => if i = n + 2 then N else c i
    have hold (i : ℕ) (hi : i < n + 2) : c' i = c i := by simp [c', show i ≠ n + 2 by omega]
    have hnew : c' (n + 2) = N := by simp [c']
    refine ⟨c', ?_, ?_, hnew, ?_, ?_⟩
    · rw [hold 0 (by omega)]; exact hc0
    · rw [hold 1 (by omega)]; exact hc1
    · intro i hi
      by_cases hin : i < n
      · rw [hold i (by omega), hold (i + 1) (by omega), hold (i + 2) (by omega)]
        exact hc i hin
      · have hie : i = n := by omega
        subst i
        rw [hnew, hold n (by omega), hold (n + 1) (by omega), hcn]
        exact hlast
    · rw [hold (n + 1) (by omega), hcn]
      ring

/-- Carries for membership in the completed two-dimensional period lattice. -/
theorem raw_carries (n : ℕ) (p q : ℕ → ℤ) (μ ν : ℤ)
    (hq : q (n + 1) = 0)
    (hraw : raw (n + 1) p q =
      (2 * μ) • (a n + eps n • a 0) + ν • (a (n + 1) - eps n • a 0)) :
    ∃ c : ℕ → ℤ, c 0 = -eps n * (2 * μ - ν) ∧ c 1 = 0 ∧ c (n + 1) = ν ∧
      (∀ i < n, p i - q i - 2 * q (i + 1) =
        4 * c (i + 2) + c (i + 1) - c i) ∧
      p n - q n = 2 * μ + ν - c n := by
  have hv : (∑ i ∈ Finset.range (n + 1),
      (p i - q i - 2 * q (i + 1)) • a i) =
      (2 * μ) • a n + ν • a (n + 1) + (eps n * (2 * μ - ν)) • a 0 := by
    rw [raw_coefficients, hq] at hraw
    simp only [mul_zero, zero_smul, add_zero] at hraw
    rw [hraw]
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨c, hc0, hc1, hcn, hc, hl⟩ := integer_carries n
    (fun i => p i - q i - 2 * q (i + 1)) (2 * μ) ν (eps n * (2 * μ - ν)) hv
  refine ⟨c, ?_, hc1, hcn, hc, ?_⟩
  · rw [hc0]; ring
  · simpa [hq] using hl

end Erdos1Disproof.Local
