import Submission.Defs

/-! # Shifted chart digit vectors separate integer arguments in the bounded interval. -/
namespace E138

theorem exists_dig_ne {B m K R n n' : ℕ} (hm : 0 < m) (hK : 0 < K)
    (_hR : 1 < R) (hn : n < n') (hbound : K*n' < R^B) (j : Fin m) :
    ∃ i : Fin B, dig m K R n i.val j.val ≠ dig m K R n' i.val j.val := by
  by_contra! heq
  let Δ (i : ℕ) : ℤ := chart m K R n' i j.val - chart m K R n i j.val
  have hstep (i : ℕ) (hi : i < B) : Δ i = (R:ℤ) * Δ (i+1) := by
    have h := heq ⟨i,hi⟩
    dsimp only [dig] at h
    dsimp [Δ]
    linear_combination -h
  have ht (i : ℕ) (hi : i ≤ B) : Δ 0 = (R:ℤ)^i * Δ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        Δ 0 = (R:ℤ)^i * Δ i := ih (by omega)
        _ = (R:ℤ)^(i+1)*Δ (i+1) := by rw [hstep i (by omega), pow_succ, mul_assoc]
  have h0 (x : ℕ) : chart m K R x 0 j.val = (K:ℤ)*x := by
    have hfrac : 0 ≤ (j.val:ℝ)/(m:ℝ) := by positivity
    have hfrac' : (j.val:ℝ)/(m:ℝ) < 1 := (div_lt_one (by exact_mod_cast hm)).mpr (by exact_mod_cast j.isLt)
    unfold chart
    rw [pow_zero, div_one]
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  have hΔ0 : Δ 0 = (K:ℤ)*n' - K*n := by simp only [Δ,h0]
  have hpos : 0 < Δ 0 := by rw [hΔ0]; exact sub_pos.mpr (by gcongr)
  have hlt : Δ 0 < (R:ℤ)^B := by
    rw [hΔ0]
    have hbound' : (K:ℤ)*n' < (R:ℤ)^B := by exact_mod_cast hbound
    exact (sub_le_self _ (by positivity)).trans_lt hbound'
  have hz : Δ 0 = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt hpos.le hlt ⟨Δ B, ht B le_rfl⟩
  omega

end E138
