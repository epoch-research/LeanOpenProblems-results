import Submission.Stages

/-! # Uniform numerical room for a rich route

Besides the original forbidden set we budget two external endpoints and
three sites per class link (two crossing endpoints and one common neighbor).
-/

namespace EG.Route.RichRouting

open Filter

noncomputable def allowance (n q : ℕ) : ℕ := scale n 0.04 + 3*q + 2

/-- The two strict comparisons needed to find a surviving edge and a
surviving common neighbor. `t` counts saturated vertices. -/
structure Room (n : ℕ) : Prop where
  endpoint : scale n 0.58 ≤ scale n 0.79
  crossing : ∀ {q h t : ℕ}, (q : ℝ) ≤ (n : ℝ)^(0.02 : ℝ) → h ≤ scale n 1.031 →
    t * scale n 0.79 ≤ 2*h →
    ((h + (allowance n q + t)*n : ℕ) : ℝ) < (n : ℝ)^(1.26 : ℝ)
  gap : ∀ {q : ℕ}, (q : ℝ) ≤ (n : ℝ)^(0.02 : ℝ) →
    ((allowance n q + 2*scale n 0.79 : ℕ) : ℝ) < (n : ℝ)^(0.80 : ℝ)

theorem eventually_room : ∀ᶠ n : ℕ in atTop, Room n := by
  filter_upwards [eventually_ge_atTop 1,
    Classes.eventually_mul_rpow_le 14 (show (1.241 : ℝ) < 1.26 by norm_num),
    Classes.eventually_mul_rpow_le 12 (show (0.79 : ℝ) < 0.80 by norm_num)] with n hn he hg
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have mono {a b : ℝ} (hab : a ≤ b) := Real.rpow_le_rpow_of_exponent_le hn1 hab
  have budget {q : ℕ} (hq : (q : ℝ) ≤ (n : ℝ)^(0.02 : ℝ)) :
      (allowance n q : ℝ) ≤ 7*(n : ℝ)^(0.04 : ℝ) := by
    dsimp only [allowance]
    push_cast
    linarith only [Classes.ceil_rpow_le_twice hn (show (0 : ℝ) ≤ 0.04 by norm_num),
      hq.trans (mono (show (0.02 : ℝ) ≤ 0.04 by norm_num)),
      Real.one_le_rpow hn1 (show (0 : ℝ) ≤ 0.04 by norm_num)]
  refine ⟨Nat.ceil_mono (mono (by norm_num)), ?_, ?_⟩
  · intro q h t hq hh ht
    have hh' : (h : ℝ) ≤ 2*(n : ℝ)^(1.031 : ℝ) :=
      (show (h : ℝ) ≤ (scale n 1.031 : ℝ) by exact_mod_cast hh).trans
        (Classes.ceil_rpow_le_twice hn (by norm_num))
    have ht' : (t : ℝ) ≤ 4*(n : ℝ)^(0.241 : ℝ) := by
      apply le_of_mul_le_mul_right (a := (n : ℝ)^(0.79 : ℝ)) _ (by positivity)
      calc
        _ ≤ (t : ℝ)*(scale n 0.79 : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
        _ ≤ 2*(h : ℝ) := by exact_mod_cast ht
        _ ≤ 4*(n : ℝ)^(1.031 : ℝ) := by linarith only [hh']
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hp]; norm_num
    have hsites : (allowance n q : ℝ) + t ≤ 11*(n : ℝ)^(0.241 : ℝ) := by
      linarith only [budget hq, ht', mono (show (0.04 : ℝ) ≤ 0.241 by norm_num)]
    have hstars := mul_le_mul_of_nonneg_right hsites hp.le
    rw [mul_assoc (11 : ℝ), ← Real.rpow_add_one hp.ne',
      show (0.241 : ℝ) + 1 = 1.241 by norm_num] at hstars
    push_cast
    linarith only [hstars, hh', mono (show (1.031 : ℝ) ≤ 1.241 by norm_num), he,
      Real.rpow_pos_of_pos hp (1.241 : ℝ)]
  · intro q hq
    push_cast
    linarith only [budget hq, Classes.ceil_rpow_le_twice hn (show (0 : ℝ) ≤ 0.79 by norm_num),
      mono (show (0.04 : ℝ) ≤ 0.79 by norm_num), hg, Real.rpow_pos_of_pos hp (0.79 : ℝ)]

end EG.Route.RichRouting
