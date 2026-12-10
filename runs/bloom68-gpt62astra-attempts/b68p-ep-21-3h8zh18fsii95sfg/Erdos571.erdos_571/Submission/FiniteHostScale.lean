import Submission.Incidence

/-! Interpolation from a geometric sequence of finite-field sizes to every large order. -/
namespace TurEx.FiniteHost

/-- Use the largest geometric scale that fits after accounting for both vertex classes. -/
private lemma choose_scale {B n : ℕ} (hB : 1 < B) (hn : 2 * B ≤ n) :
    ∃ m : ℕ, 0 < m ∧ 2 * B ^ m ≤ n ∧ n ≤ (2 * B) * B ^ m := by
  have hd : B ≤ n / 2 := by omega
  have h0 : n / 2 ≠ 0 := by omega
  let m := Nat.log B (n / 2)
  refine ⟨m, (Nat.le_log_iff_pow_le hB h0).mpr (by simpa using hd), ?_, ?_⟩
  · have h : B ^ m ≤ n / 2 := Nat.pow_log_le_self B h0
    omega
  · have h : n / 2 < B ^ (m+1) := Nat.lt_pow_succ_log_self hB _
    rw [pow_succ] at h
    calc n ≤ 2 * (B ^ m * B) := by omega
         _ = (2 * B) * B ^ m := by ring

/-- A field with `q = Q^m` can be chosen so that both its vertex budget and
its edge lower bound have the required scale for `n`. -/
theorem scales {a b Q : ℕ} (ha : 0 < a) (hab : a ≤ b) (hQ : 1 < Q) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, 0 < m ∧
      2 * (Q ^ m) ^ b ≤ n ∧
      c * (n : ℝ) ^ (2 - (a : ℝ) / b) ≤ ((Q ^ m) ^ (b + (b-a)) : ℕ) := by
  let B := Q ^ b
  let α : ℝ := 2 - (a : ℝ) / b
  have hb : 0 < b := ha.trans_le hab
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hα : 0 ≤ α := by
    have h : (a : ℝ) / b ≤ 1 := (div_le_one hbR).mpr (by exact_mod_cast hab)
    dsimp [α]; linarith
  have hB : 1 < B := Nat.one_lt_pow hb.ne' hQ
  let M : ℝ := (2 * B : ℕ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hp : 0 < M ^ α := Real.rpow_pos_of_pos hM _
  refine ⟨(M ^ α)⁻¹, inv_pos.mpr hp, 2 * B, fun n hn ↦ ?_⟩
  obtain ⟨m,hm,hlo,hhi⟩ := choose_scale hB hn
  have eqb : B ^ m = (Q ^ m) ^ b := by simp only [B, ← pow_mul, Nat.mul_comm b m]
  rw [eqb] at hlo hhi
  refine ⟨m,hm,hlo, ?_⟩
  let q : ℝ := (Q ^ m : ℕ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hhi' : (n : ℝ) ≤ M * q ^ b := by dsimp [M,q]; exact_mod_cast hhi
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hhi' hα
  rw [Real.mul_rpow hM.le (pow_nonneg hq b), ← Real.rpow_natCast_mul hq] at hpow
  have hE : (b : ℝ) * α = ((b + (b-a) : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hab]
    dsimp [α]
    field_simp
    ring
  rw [hE, Real.rpow_natCast] at hpow
  rw [Nat.cast_pow]
  calc
    (M ^ α)⁻¹ * (n : ℝ) ^ α ≤ (M ^ α)⁻¹ * (M ^ α * q ^ (b + (b-a))) :=
      mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hp.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

end TurEx.FiniteHost
