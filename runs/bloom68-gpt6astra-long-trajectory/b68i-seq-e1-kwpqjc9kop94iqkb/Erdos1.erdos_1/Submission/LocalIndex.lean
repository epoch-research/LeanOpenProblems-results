import Submission.LocalRecurrence

/-! The period determinant, its exact index, and whole-lattice parity. -/

open scoped BigOperators
open Matrix

namespace Erdos1Disproof.Local

/-- The second coordinate of the label recurrence. -/
def F (n : ℕ) : ℤ := a n 1

@[simp] theorem F_zero : F 0 = 0 := rfl
@[simp] theorem F_one : F 1 = 1 := rfl
@[simp] theorem F_rec (n : ℕ) : F (n + 2) = F (n + 1) + 4 * F n := by
  simp [F, Pi.add_apply]

theorem F_nonneg (n : ℕ) : 0 ≤ F n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more n h0 h1 => rw [F_rec]; omega

/-- A sufficient elementary exponential bound; no Binet formula is needed. -/
theorem F_succ_bound (n : ℕ) : F (n + 1) ≤ (3 : ℤ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num [F_rec]
  | more n h0 h1 =>
    rw [F_rec (n + 1), pow_succ, pow_succ]
    rw [pow_succ] at h1
    have hh : 0 ≤ (3 : ℤ) ^ n := by positivity
    nlinarith

theorem F_bound (n : ℕ) : F n ≤ (3 : ℤ) ^ n := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := F_succ_bound n
    rw [pow_succ]
    have hh : 0 ≤ (3 : ℤ) ^ n := by positivity
    nlinarith

def det2 (x y : Plane) : ℤ := x 0 * y 1 - x 1 * y 0

theorem det2_a (n : ℕ) : det2 (a n) (a (n + 1)) = (-4 : ℤ) ^ n := by
  induction n with
  | zero => norm_num [det2]
  | succ n ih =>
    rw [a_rec]
    calc
      det2 (a (n + 1)) (a (n + 1) + (4 : ℤ) • a n) =
          -4 * det2 (a n) (a (n + 1)) := by
        simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ = (-4 : ℤ) ^ (n + 1) := by rw [ih, pow_succ]; ring

/-- Columns are `2(a_n + eps_n u)` and `a_(n+1) - eps_n u`. -/
def periodMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![2 * (a n 0 + eps n), a (n + 1) 0 - eps n],
    ![2 * a n 1, a (n + 1) 1]]

theorem period_det (n : ℕ) :
    (periodMatrix n).det = 2 * eps n * ((4 : ℤ) ^ n + F (n + 1) + F n) := by
  have he : (-4 : ℤ) ^ n = eps n * (4 : ℤ) ^ n := by
    rw [eps, ← mul_pow]
    norm_num
  have hd := det2_a n
  rw [he] at hd
  rw [Matrix.det_fin_two]
  change 2 * (a n 0 + eps n) * a (n + 1) 1 -
    (a (n + 1) 0 - eps n) * (2 * a n 1) = _
  dsimp [det2, F] at hd ⊢
  nlinarith

theorem index_factor_pos (n : ℕ) : 0 < (4 : ℤ) ^ n + F (n + 1) + F n := by
  have h0 := F_nonneg n
  have h1 := F_nonneg (n + 1)
  have hp : 0 < (4 : ℤ) ^ n := by positivity
  omega

theorem period_det_ne (n : ℕ) : (periodMatrix n).det ≠ 0 := by
  rw [period_det]
  have he : eps n ≠ 0 := by have := eps_sq n; intro hz; simp [hz] at this
  exact mul_ne_zero (mul_ne_zero (by norm_num) he) (ne_of_gt (index_factor_pos n))

def period (n : ℕ) : AddSubgroup Plane :=
  (Matrix.toLin' (periodMatrix n)).range.toAddSubgroup

theorem period_index (n : ℕ) :
    (period n).index = 2 * ((4 : ℤ) ^ n + F (n + 1) + F n).natAbs := by
  rw [period, index_matrix_range _ (period_det_ne n), period_det]
  simp [Int.natAbs_mul, eps, Int.natAbs_pow]

theorem period_index_int (n : ℕ) :
    ((period n).index : ℤ) = 2 * ((4 : ℤ) ^ n + F (n + 1) + F n) := by
  rw [period_index]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Int.natCast_natAbs]
  rw [abs_of_pos (index_factor_pos n)]

theorem period_index_real (n : ℕ) :
    ((period n).index : ℝ) = 2 * ((4 : ℝ) ^ n + (F (n + 1) : ℝ) + (F n : ℝ)) := by
  exact_mod_cast period_index_int n

theorem period_finiteIndex (n : ℕ) : (period n).FiniteIndex := by
  refine ⟨?_⟩
  intro hz
  have h := period_index_int n
  rw [hz] at h
  have := index_factor_pos n
  norm_num at h
  omega

theorem period_apply (n : ℕ) (v : Plane) :
    (Matrix.toLin' (periodMatrix n)) v =
      (2 * v 0) • (a n + eps n • a 0) + v 1 • (a (n + 1) - eps n • a 0) := by
  change (periodMatrix n) *ᵥ v = _
  ext i
  fin_cases i <;>
    simp [periodMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.add_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem mem_period (n : ℕ) (x : Plane) : x ∈ period n ↔
    ∃ μ ν : ℤ, x = (2 * μ) • (a n + eps n • a 0) +
      ν • (a (n + 1) - eps n • a 0) := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v 0, v 1, hv.symm.trans (period_apply n v)⟩
  · rintro ⟨μ, ν, hx⟩
    refine ⟨![μ, ν], ?_⟩
    simpa only [period_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using hx.symm

/-- Parity is already present in the two-dimensional quotient. -/
def chi : Plane →+ ZMod 2 where
  toFun x := (x 0 + x 1 : ℤ)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, Int.cast_add]; ring

@[simp] theorem chi_a (n : ℕ) : chi (a n) = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [chi]
  | one => norm_num [chi]
  | more n h0 h1 =>
    rw [a_rec, map_add, map_zsmul, h0, h1]
    decide

@[simp] theorem eps_mod_two (n : ℕ) : (eps n : ZMod 2) = 1 := by
  rcases eps_cases n with h | h <;> rw [h] <;> decide

theorem chi_period {n : ℕ} {x : Plane} (hx : x ∈ period n) : chi x = 0 := by
  obtain ⟨μ, ν, rfl⟩ := (mem_period n x).mp hx
  simp only [map_add, map_sub, map_zsmul, chi_a]
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [zsmul_eq_mul, eps_mod_two, Int.cast_mul, h2]

end Erdos1Disproof.Local
