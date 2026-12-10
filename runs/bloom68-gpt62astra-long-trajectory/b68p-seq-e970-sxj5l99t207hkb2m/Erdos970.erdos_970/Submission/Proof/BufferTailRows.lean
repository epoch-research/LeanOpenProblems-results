import Submission.Proof.BufferTailBand
import Submission.Proof.SharpCap

/-! # Sharp caps at individualized near levels and a common far level -/
namespace Erdos970.Research.Brun.Edge.Buffer.Tail
open Finset Real
noncomputable section

private theorem row_cap {m p : ℕ} {H X : ℝ} (hp : p.Prime) (hpz : cut (log m) H < (p : ℝ))
    (hX : 1 < X) (hroom : sqrt X ≤ cut (log m) H) (a : ℤ) :
    ((liv (primePrefix (log m) H) p a m).card : ℝ) ≤
      2 * ((m : ℝ) / p) / log X + 256 * X / (log X) ^ 2 := by
  apply Sharp.sharp_row_cap (fun _ hq => (mem_prefix_iff.mp hq).1) hX
    (Nat.primesLE_mono (Nat.floor_mono hroom)) hp.pos
  intro q hq
  obtain ⟨hq', hqz⟩ := mem_prefix_iff.mp hq
  exact (Nat.coprime_primes hp hq').mpr fun he => hpz.not_ge (he ▸ hqz)

/-- In the near band one can use the actual row length in both terms. -/
theorem near_row_cap {m p : ℕ} {H D : ℝ} (hL : 64 ≤ log m) (hsq : H ^ 2 ≤ log m)
    (hD : 1 ≤ D) (hp : p ∈ band (log m) H D) (a : ℤ) :
    ((liv (primePrefix (log m) H) p a m).card : ℝ) ≤
      2 * primaryUnit ((m : ℝ) / p) + 256 * secondaryUnit ((m : ℝ) / p) := by
  obtain ⟨hp', hpz, hpb⟩ := mem_band.mp hp
  have hm := zero_lt_one.trans ((log_pos_iff m.cast_nonneg).mp (by linarith only [hL]))
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp'.pos
  have hlog := log_le_log hp₀ hpb
  rw [log_cut] at hlog
  have hX : 1 < (m : ℝ) / p := (log_pos_iff (div_pos hm hp₀).le).mp (by
    rw [log_div hm.ne' hp₀.ne']; linarith only [hlog, hL, hD])
  apply (row_cap hp' hpz hX (sqrt_row_room hm hL hsq hpz.le) a).trans_eq
  unfold primaryUnit secondaryUnit; ring

/-- For *every* far prime use `X = m / cut (log m) D`, even if `p > m`.
Only the inequality `m/p ≤ X` is used, not positivity of `log(m/p)`. -/
theorem far_row_cap {m p : ℕ} {H D : ℝ} (hL : 64 ≤ log m) (hsq : H ^ 2 ≤ log m)
    (hD : 1 ≤ D) (hDH : D ≤ H) (hp : p.Prime) (hpb : cut (log m) D < (p : ℝ)) (a : ℤ) :
    ((liv (primePrefix (log m) H) p a m).card : ℝ) ≤
      20 * exp D * (log m / sqrt m) * secondaryUnit m := by
  let L := log (m : ℝ)
  let b₀ := cut L D
  let X := (m : ℝ) / b₀
  have hL₀ : 0 < L := by dsimp only [L]; linarith only [hL]
  have hm := zero_lt_one.trans ((log_pos_iff m.cast_nonneg).mp hL₀)
  have hroot := sqrt_pos.mpr hm
  have hb₀ : 0 < b₀ := cut_pos ..
  have hX₀ : 0 < X := div_pos hm hb₀
  have hlX : log X = L / 2 + D := by
    rw [show X = (m : ℝ) / cut L D from rfl, log_div hm.ne' hb₀.ne', log_cut]
    dsimp only [L]; ring
  have hhalf : L / 2 ≤ log X := by linarith only [hlX,hD]
  have hX : 1 < X := (log_pos_iff hX₀.le).mp ((half_pos hL₀).trans_le hhalf)
  have hzb := cut_anti L hDH
  have hcap := row_cap hp (hzb.trans_lt hpb) hX (sqrt_row_room hm hL hsq hzb) a
  have ht : (m : ℝ) / p ≤ X := div_le_div_of_nonneg_left hm.le hb₀ hpb.le
  have he : X = sqrt m * exp D := by
    rw [← exp_log hX₀, hlX, exp_add, ← log_sqrt m.cast_nonneg, exp_log hroot]
  have hcoeff : 4 + 1024 / L ≤ 20 := by
    have : 1024 / L ≤ 16 := (div_le_iff₀ hL₀).mpr (by dsimp only [L]; linarith only [hL])
    linarith only [this]
  calc
    _ ≤ 2 * ((m : ℝ) / p) / log X + 256 * X / (log X) ^ 2 := hcap
    _ ≤ 2 * X / (L / 2) + 256 * X / (L / 2) ^ 2 := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (log_pos hX).le).trans
          (div_le_div_of_nonneg_left (by positivity) (half_pos hL₀) hhalf)
      · exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (half_pos hL₀))
          (pow_le_pow_left₀ (half_pos hL₀).le hhalf 2)
    _ = (4 + 1024 / L) * (X / L) := by ring
    _ ≤ 20 * (X / L) := mul_le_mul_of_nonneg_right hcoeff (div_nonneg hX₀.le hL₀.le)
    _ = 20 * exp D * (L / sqrt m) * ((sqrt (m : ℝ)) ^ 2 / L ^ 2) := by
      rw [he]; field_simp [hroot.ne', hL₀.ne']
    _ = _ := by rw [sq_sqrt m.cast_nonneg]; rfl

end
end Erdos970.Research.Brun.Edge.Buffer.Tail
