import Submission.TypeITail
import Submission.Floor
import Submission.Obstruct
/-! Sum the residue-class errors over the two divisor expansions. -/
noncomputable section
namespace E821.Frame
open Finset Real
variable {a : Frame} {D : Finset ℕ}

private lemma per_parcel (hD : a.Stock D) (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ a.X)
    (b : a.Parcel) (hb : b ∈ a.pack D) :
    (∑ p ∈ a.index, |∑ n ∈ Ico u v, term (key p) (a.code b) n|) ≤
      (a.U:ℝ)^3 * 4 + (a.X:ℝ) * (1/(a.K:ℝ)^3900) * (a.code b:ℝ)⁻¹ := by
  have h := sum_le_sum fun p (hp : p ∈ a.index) =>
    floor_bound _ _ u v (a.key_pos hp) (a.pack_pos hD.good hb) hu huv
  refine h.trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast a.card_index) (by norm_num)) ?_
  refine le_trans ?_ (mul_le_mul (mul_le_mul (Nat.cast_le.mpr hv)
    (obstruction a _ (hD.code_rough hb) (hD.code_le hb)) (by positivity) (by positivity)) le_rfl
    (by positivity) (by positivity))
  rw [mul_sum,sum_mul,sum_filter]
  exact sum_le_sum fun p _ => by split <;> simp [*,div_eq_mul_inv]

lemma parcel_total (hD : a.Stock D) :
    (↑(a.pack D).card : ℝ) * (a.U:ℝ)^3 * 4 ≤ (a.X:ℝ)/a.K^4000 := by
  have hu := a.upos; have hk := a.kr; have hx := a.xpos
  have hi : (a.K:ℝ)^200000 ≤ (a.U:ℝ) := by exact_mod_cast a.kU
  have h : ((a.pack D).card:ℝ) ≤ (a.X:ℝ)/a.U^18 := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast hD.pack_le
  rw [show (4:ℝ) = 2^2 by norm_num]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)).trans ?_
  grow [a.k2,hi]

lemma light_approx (hD : a.Stock D) (F : ℕ → ℕ → ℝ) (hf : a.Light F)
    (u v : ℕ) (hu : a.X/16 ≤ u) (huv : u ≤ v) (hv : v ≤ a.X) :
    |a.lightApprox D (a.separate F) u v| ≤ (a.X:ℝ)/a.K^2000 := by
  have hu0 : 0 < u := (a.upos.trans a.u_small).trans_le hu
  have hk := a.kr; have hx := a.xpos
  let B := (a.X:ℝ) * (1/(a.K:ℝ)^3900)
  rw [lightApprox_eq]
  calc
    _ ≤ (a.K:ℝ)^3 * ∑ b ∈ a.pack D, ((a.U:ℝ)^3 * 4 + B * (a.code b:ℝ)⁻¹) := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun b hb => ?_)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (per_parcel hD u v hu0 huv hv b hb) (by positivity))
      rw [mul_sum]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp => ?_)
      rw [abs_mul,abs_mul,pow_succ']
      exact mul_le_mul_of_nonneg_right (mul_le_mul (a.charge_le b)
        (a.sign_bound _ (a.separate_light _ hf) hp) (abs_nonneg _) (by positivity)) (abs_nonneg _)
    _ ≤ (a.K:ℝ)^3 * ((a.X:ℝ)/a.K^4000 + B * (a.K:ℝ)^2) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add (parcel_total hD)
        (mul_le_mul_of_nonneg_left hD.pack_harm (by unfold B; positivity))) (by positivity)
    _ ≤ _ := by
      rw [mul_add]; unfold B
      exact le_trans (add_le_add (by grow [a.k2]) (by grow [a.k2])) (add_halves _).le

theorem typeI (hD : a.Stock D) (F : ℕ → ℕ → ℝ) (hf : a.Light F)
    (u v : ℕ) (hu : a.X/16 ≤ u) (huv : u ≤ v) (hv : v ≤ a.X) :
    |a.lightSum D F u v| ≤ (a.X:ℝ)/a.K^1000 := by
  rw [light_separate]
  have hx := a.xpos; have hk := a.kr
  have tri (x y : ℝ) : |x| ≤ |x-y| + |y| := by simpa using abs_sub_le x y 0
  refine (tri _ _).trans ((add_le_add (light_error hD _ (a.separate_light _ hf)
    u v hu hv) (light_approx hD F hf u v hu huv hv)).trans ?_)
  rw [← two_mul]
  grow [a.k2]
end E821.Frame
