import FormalConjecturesUtil

/-! Notation for the estimates on finite sums. -/

noncomputable section
namespace ET
open Finset Real Filter

/-- Positive integers in the real interval `(x,y]`. -/
def box (x y : ℝ) := Ioc ⌊x⌋₊ ⌊y⌋₊

def dyad (x : ℝ) := box x (2*x)

theorem mem_box {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) : n ∈ box x y ↔ x < n ∧ (n : ℝ) ≤ y := by
  rw [box, mem_Ioc, Nat.floor_lt hx]
  exact and_congr_right fun h ↦ Nat.le_floor_iff' (by rintro rfl; simp at h; linarith)

theorem mem_dyad {x : ℝ} {n : ℕ} (hx : 0 ≤ x) : n ∈ dyad x ↔ x < n ∧ (n : ℝ) ≤ 2*x :=
  mem_box hx

theorem pos_of_mem_box {x y : ℝ} {n : ℕ} (h : n ∈ box x y) : 0 < n :=
  lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp h).1

theorem pos_of_mem_dyad {x : ℝ} {n : ℕ} (h : n ∈ dyad x) : 0 < n :=
  pos_of_mem_box h

/-- Primes in `(x,y]`. -/
def primes (x y : ℝ) := (box x y).filter Nat.Prime

theorem mem_primes {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) :
    n ∈ primes x y ↔ (x < n ∧ (n : ℝ) ≤ y) ∧ n.Prime := by
  rw [primes, mem_filter, mem_box hx]

theorem prime_of_mem {x y : ℝ} {n : ℕ} (h : n ∈ primes x y) : n.Prime :=
  (mem_filter.mp h).2

def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, 1/(p : ℝ)

def hits (s : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ s, if p ∣ n then (1 : ℝ) else 0

/-- The unit complex number of argument `x` in radians. -/
def wave (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)

@[simp] theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]

/-- Multiplicative character sampled at integral frequencies. -/
def chi (t : ℤ) (n : ℕ) := wave ((t : ℝ) * log n)

@[simp] theorem norm_chi (t : ℤ) (n : ℕ) : ‖chi t n‖ = 1 := norm_wave _

theorem chi_mul (t : ℤ) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    chi t (n*m) = chi t n * chi t m := by
  simp only [chi, Nat.cast_mul, log_mul (by exact_mod_cast hn : (n : ℝ) ≠ 0)
    (by exact_mod_cast hm : (m : ℝ) ≠ 0), mul_add, wave_add]

theorem chi_eq_zpow (t : ℤ) (n : ℕ) : chi t n = wave (log n) ^ t := by
  simp [chi, wave, mul_assoc, Complex.exp_int_mul]

/-- An unnormalised Dirichlet polynomial. -/
def dp (s : Finset ℕ) (f : ℕ → ℂ) (t : ℤ) : ℂ := ∑ n ∈ s, f n * chi t n

/-- Integral frequencies of absolute value at most `x`. -/
def freqs (x : ℝ) : Finset ℤ := Icc (-⌊x⌋) ⌊x⌋

theorem mem_freqs {x : ℝ} {t : ℤ} : t ∈ freqs x ↔ |(t : ℝ)| ≤ x := by
  rw [freqs, mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs]

end ET
