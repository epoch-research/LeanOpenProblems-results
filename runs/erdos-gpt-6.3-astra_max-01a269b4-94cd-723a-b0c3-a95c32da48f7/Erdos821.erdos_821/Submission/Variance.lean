import Submission.Cross
import Submission.Grid
import Submission.Pairing
import Submission.Centering
import Submission.Diagonal
import Submission.Split
import Submission.Off
import Submission.Full
import Submission.TailLS
/-! Dispersion in dyadic Type II boxes. -/
noncomputable section
namespace E821.Frame
open Finset Real
variable {a : Frame} {N M R H c : ℕ}

theorem ray_bound (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α)
    (D : Finset ℕ) (f : ℕ → ℝ) (hf : a.Tail N c D f) :
    energy R c (a.ray N α (a.val D f)) ≤
      (a.density D f 1)^2 * a.spec N R c α + scale N M / (a.K:ℝ)^800 := by
  have hd := diag_bound s α ha D f hf
  have ho := (le_abs_self _).trans (off_bound s α ha D f hf)
  have hr := ref_split s α
  rw [a.ref_eq N R c s.rp] at hr
  have hr' := mul_le_mul_of_nonneg_left (hr.trans (ls_error s α ha)) (sq_nonneg (a.density D f 1))
  have hz : |a.density D f 1| ≤ (a.K:ℝ)^3 := by simpa using density_bound s D f hf 1 le_rfl
  have he := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at he
  have hp : 0 < scale N M := by have := s.np; have := s.mp; unfold scale; positivity
  have hk := a.kr
  let T := scale N M / (a.K:ℝ)^801
  have h1 : scale N M / (a.K:ℝ)^1500 ≤ T := by unfold T; grow [a.k2]
  have h2 : scale N M / (a.K:ℝ)^2000 ≤ T := by unfold T; grow [a.k2]
  have h3 : (a.density D f 1)^2 * (scale N M / (a.K:ℝ)^900) ≤ T := by
    refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
    unfold T; grow [a.k2]
  have h4 : 2^2*T ≤ scale N M / (a.K:ℝ)^800 := by
    unfold T; grow [show (2:ℝ)^2 ≤ a.K by linarith [a.k100]]
  rw [ray_split s]
  linarith only [hd, ho, hr', h1, h2, h3, h4]

lemma proj_bound (s : a.Span N M R H c) (α : ℕ → ℝ) :
    energy R c (a.proj N α) ≤ a.spec N R c α := by
  rw [spec,mul_sum]
  exact sum_le_sum fun r hr => project_power r _ _ (dy_pos hr) _ _

lemma energy_sub (R c : ℕ) (v w : ℕ → ℕ → ℝ) (z : ℝ) :
    energy R c (fun r m => v r m - z * w r m) =
    energy R c v + z^2 * energy R c w - 2*z * inner R c v w := by
  unfold energy inner
  rw [mul_sum,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by ring

theorem single_dispersion (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α) :
    energy R c (a.fluct N α a.single a.mean1) ≤ scale N M / (a.K:ℝ)^700 := by
  have hs : a.density {1} (fun _ => 1) 1 = a.mean1 := by simp [density,mass_one]
  have hr := ray_bound s α ha _ _ (tail_one s)
  rw [hs] at hr
  change energy R c (a.ray N α a.single) ≤ _ at hr
  have hw := mul_le_mul_of_nonneg_left (proj_bound s α) (sq_nonneg a.mean1)
  have hi := (abs_le.mp (cross s α ha (grid_ok s))).1
  have hm := mul_le_mul_of_nonneg_left hi a.mean1_nn
  have hp : 0 < scale N M := by have := s.np; have := s.mp; unfold scale; positivity
  have hk := a.kr
  let T := scale N M / (a.K:ℝ)^701
  have h1 : scale N M / (a.K:ℝ)^800 ≤ T := by unfold T; grow [a.k2]
  have h2 : a.mean1 * (scale N M / (a.K:ℝ)^1500) ≤ T := by
    refine (mul_le_of_le_one_left (by positivity) a.mean1_le).trans ?_
    unfold T; grow [a.k2]
  have h3 : 2^2*T ≤ scale N M / (a.K:ℝ)^700 := by
    unfold T; grow [show (2:ℝ)^2 ≤ a.K by linarith [a.k100]]
  have h0 : 0 ≤ T := by unfold T; positivity
  unfold fluct
  rw [energy_sub]
  linarith only [hr, hw, hm, h0, h1, h2, h3]

theorem dispersion (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α)
    (B : Finset ℕ) (hb : a.Tail N c B (fun _ => 1)) :
    energy R c (a.fluct N α (a.weight B) (a.mass B)) ≤ scale N M / (a.K:ℝ)^600 := by
  refine centering s α B hb (single_dispersion s α ha) ?_
  intro D f hf hz
  apply (ray_bound s α ha D f hf).trans
  rw [hz,zero_pow (by decide : 2≠0),zero_mul,zero_add]
  exact div_le_div_of_nonneg_left (by unfold scale; positivity) (pow_pos a.kr _) (pow_le_pow_right₀ a.moments.pos (by decide))
end E821.Frame
