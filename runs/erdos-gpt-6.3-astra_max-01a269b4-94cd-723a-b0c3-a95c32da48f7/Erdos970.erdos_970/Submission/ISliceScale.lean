import Submission.LocDef
import Submission.PrEst

/-!
# Room for the two discarded sets in the slice argument

The parameters `B,C` are fixed when `x` tends to infinity. The short ratio
`x/(R*S)` is then bounded by `J`, whereas `S` exceeds `J^50`. We can thus
pay for the prime densities in both large blocks and still discard `x/J^3`
uncovered pairs and `J^40` second primes at small relative cost.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Loc.SliceAux
open Real Finset Filter

/-- Hypotheses for consistency together with the two loss estimates. -/
structure Budget (x R S : ℝ) : Prop where
  hJ : 10 ≤ J x
  hX : J x ^ 100 ≤ x
  hlog : log x ≤ J x
  hS : J x ^ 50 ≤ S
  pairs : x / J x ^ 3 ≤ ((block R).card:ℝ) * (block S).card / 100
  primes : J x ^ 40 ≤ ((block S).card:ℝ) / 100

/-- Applied at `u = log x`, this says that `J x` eventually dominates
any fixed power of `log x`. -/
private lemma log_small (K : ℝ) : ∀ᶠ u : ℝ in atTop, K * log u ≤ √u := by
  have hK : 0 < |K| + 1 := by positivity
  filter_upwards [eventually_gt_atTop 1,
    (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound (one_div_pos.mpr hK)]
    with u hu h
  rw [Real.norm_eq_abs, abs_of_pos (log_pos hu), Real.norm_eq_abs, ← sqrt_eq_rpow,
      abs_of_nonneg (sqrt_nonneg _), one_div, inv_mul_eq_div] at h
  refine le_trans ?_ ((le_div_iff₀' hK).mp h)
  exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (log_pos hu).le

/-- As `J` grows much faster than `log x`, a loss of `J` in counting
primes up to the scale `T` leaves a large constant to spare. -/
private lemma block_lower {x T : ℝ} (hT : 0 < T) (hTx : T ≤ x)
    (hlog : 1000 * log x ≤ J x) (hb : 0.99 * T ≤ ((block T).card:ℝ) * log T) :
    100 * T ≤ ((block T).card:ℝ) * J x := by
  have h : 1000 * log T ≤ J x :=
    (mul_le_mul_of_nonneg_left (log_le_log hT hTx) (by norm_num : (0:ℝ) ≤ 1000)).trans hlog
  linarith only [hT, hb, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (block T).card)]

/-- Uniform bounds for the blocks in a regime. No density bound for the
third block is needed in the slicing step. -/
lemma budget (B C : ℝ) : ∀ᶠ x : ℝ in atTop, ∀ R S P : ℝ,
    Regime B C x R S P → Budget x R S := by
  obtain ⟨T₀, hblocks⟩ := eventually_atTop.mp blocks
  filter_upwards [eventually_gt_atTop 0,
    tendsto_log_atTop.eventually (eventually_ge_atTop T₀),
    tendsto_log_atTop.eventually (eventually_ge_atTop (500^2)),
    tendsto_log_atTop.eventually (log_small 2),
    tendsto_log_atTop.eventually (log_small (C*B))] with x hx h₀ hlarge hl₂ hlCB
  rintro R S P ⟨w, -, hhi⟩
  have hS0 : 0 < S := by linarith [w.hS]
  have hSR : S < R := by linarith [w.hR]
  have hR0 := hS0.trans hSR
  have hJ0 : 0 < J x := exp_pos _
  have hl : 0 < log x := by linarith only [hlarge]
  have hJlog : 1000 * log x ≤ J x := by
    calc
      _ ≤ log x ^ 2 := by rw [sq]; gcongr; linarith only [hlarge]
      _ ≤ J x := by
        apply (log_le_log_iff (by positivity) hJ0).mp
        rw [log_pow, J, log_exp]
        norm_num
        exact hl₂
  have hlog : log x ≤ J x := by linarith only [hl, hJlog]
  have hJ : 10 ≤ J x := by linarith only [hlog, hlarge]
  -- `J^500 ≤ x` in logarithmic form suffices for both large-scale inequalities.
  have h500 : 500 * √(log x) ≤ log x := calc
    _ ≤ √(log x) * √(log x) :=
      mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le hlarge) (sqrt_nonneg _)
    _ = log x := Real.mul_self_sqrt hl.le
  have hX : J x ^ 100 ≤ x := by
    apply (log_le_log_iff (by positivity) hx).mp
    rw [log_pow, J, log_exp]
    norm_num
    linarith only [h500, sqrt_nonneg (log x)]
  have hS : J x ^ 50 ≤ S := by
    apply (log_le_log_iff (by positivity) hS0).mp
    rw [log_pow, J, log_exp]
    norm_num
    linarith only [h500, w.hSlog]
  -- The short ratio lies between 1 and J, uniformly over these blocks.
  have hRS : R * S ≤ x := by
    have hp : 0 < log (x/(R*S)) := by linarith only [w.hhi, log_pos w.hP]
    have h := (log_pos_iff (by positivity)).mp hp
    simpa using ((lt_div_iff₀ (by positivity : 0 < R*S)).mp h).le
  have hxRS : x ≤ J x * (R*S) := by
    apply (div_le_iff₀ (by positivity)).mp
    apply (log_le_log_iff (by positivity) hJ0).mp
    rw [J, log_exp]
    exact hhi.trans hlCB
  have hRx := (le_mul_of_one_le_right hR0.le w.hS.le).trans hRS
  have h₀S : T₀ ≤ S := (h₀.trans hlog).trans
    ((le_self_pow₀ (by linarith : 1 ≤ J x) (by decide : 50 ≠ 0)).trans hS)
  have hRb := block_lower hR0 hRx hJlog (hblocks R (h₀S.trans hSR.le)).1
  have hSb := block_lower hS0 (hSR.le.trans hRx) hJlog (hblocks S h₀S).1
  refine ⟨hJ, hX, hlog, hS, ?_, ?_⟩
  · have hSb' : S ≤ ((block S).card:ℝ) * J x := by linarith only [hSb, hS0]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    calc
      x * 100 ≤ J x * (R*S) * 100 := by gcongr
      _ = J x * (100*R) * S := by ring
      _ ≤ J x * ((block R).card * J x) * ((block S).card * J x) := by gcongr
      _ = _ := by ring
  · apply (le_div_iff₀' (by norm_num)).mpr
    apply (mul_le_mul_iff_of_pos_right hJ0).mp
    calc
      100 * J x ^ 40 * J x = 100 * J x ^ 41 := by ring
      _ ≤ 100 * J x ^ 50 := by
        gcongr
        · linarith
        · decide
      _ ≤ 100 * S := by gcongr
      _ ≤ _ := hSb

end E970.Loc.SliceAux
