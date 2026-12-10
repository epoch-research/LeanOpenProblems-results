import Submission.Proof.W31.Ordinary
import Submission.Proof.Profile4.ModelGain

/-! # Positive gain of the ordinary independent main on extended levels -/
set_option autoImplicit false
noncomputable section
namespace Pass31
open Real Finset

/-- The logarithmic error decreases past the fixed bottom. -/
theorem log_error_antitone {L R : ℝ} (hL : 1 ≤ L) (hLR : L ≤ R) :
    (1+log R)/R^2 ≤ (1+log L)/L^2 := by
  have hl := zero_lt_one.trans_le hL
  have hr := hl.trans_le hLR
  have hl' := log_nonneg hL
  have h := log_le_sub_one_of_pos (div_pos hr hl)
  rw [log_div hr.ne' hl.ne'] at h
  have h' : 1+log R-log L ≤ R/L := by linarith only [h]
  have hb : (1+log R)/R ≤ (1+log L)/L := (div_le_div_iff₀ hr hl).2 <| by
    nlinarith only [(le_div_iff₀ hl).mp h',mul_nonneg (sub_nonneg.mpr hLR) hl']
  rw [sq R, sq L, ←div_div, ←div_div]
  exact div_le_div₀ (div_nonneg (by linarith) hl.le) hb hl hLR

private theorem comparison_pair {s t : State} {K : ℝ} (hK : 0 ≤ K)
    (he : ∀ s : State, s.Good → 1 ≤ s.ell → |ordinaryMain s - ordinaryModel s| ≤ K*(1+log s.ell)/s.ell^2)
    (hs : s.Good) (ht : t.Good) (hL : 1 ≤ s.ell) (hLR : s.ell ≤ t.ell) :
    ordinaryModel t - ordinaryModel s - (2*K*(1+log s.ell))/s.ell^2 ≤
    ordinaryMain t - ordinaryMain s := by
  have hx := (abs_le.mp (he s hs hL)).2
  have hy := (abs_le.mp (he t ht (hL.trans hLR))).1
  have hsmall := mul_le_mul_of_nonneg_left (log_error_antitone hL hLR) hK
  simp only [mul_div_assoc'] at hsmall
  rw [show 2*K*(1+log s.ell)/s.ell^2 = 2*(K*(1+log s.ell)/s.ell^2) by ring]
  linarith only [hx,hy,hsmall]

/-- On a bounded shape interval above the square threshold, enlarging the
level gains a fixed multiple of `Δ(log level)`. The cost of rounding or
raising the cutoff over a dyad is included separately. -/
theorem ordinaryMain_extended_gain (S : ℝ) (hS : 4 ≤ S) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L0 > (0 : ℝ), ∀ {B₀ : ℝ} {s t : State},
    s.Good → t.Good → s.σ = false → t.σ = false → L0 ≤ s.ell → s.ell ≤ t.ell →
    s.w ≤ t.w → log t.w ≤ log s.w + B₀ → 2 ≤ s.param → t.ell / log s.w ≤ S →
    (c*(t.ell-s.ell) - C*(1+B₀+log s.ell)) / s.ell^2 ≤ ordinaryMain t - ordinaryMain s := by
  obtain ⟨k,hk,C,hC,L0,_,h⟩ := Profile4.modelPred_gain S hS
  obtain ⟨K,hK,he⟩ := ordinaryMain_asymptotic
  refine ⟨k,hk,C+2*K,by positivity,max L0 1,zero_lt_one.trans_le (le_max_right ..),?_⟩
  intro B₀ s t hs ht hσ hσ' hL hLt hw hz hpar hS'
  have hl := (le_max_right L0 1).trans hL
  have hlog := log_nonneg hl
  have hy := Good.log_w_pos hs
  have hy' := log_le_log (by exact_mod_cast (zero_lt_two.trans_le hs.1)) (Nat.cast_le.mpr hw)
  have hB : 0 ≤ B₀ := by linarith only [hz, hy']
  have hm := h ((le_max_left ..).trans hL) hLt hy hy' hz hpar hS'
  have hq := comparison_pair hK.le he hs ht hl hLt
  simp only [ordinaryModel,hσ,hσ',State.param] at hq
  change _ ≤ Profile4.modelPred t.ell (log t.w) - Profile4.modelPred s.ell (log s.w) at hm
  rw [Profile4.modelPred,Profile4.modelPred] at hm
  apply le_trans _ hq
  apply le_trans _ (sub_le_sub_right hm _)
  rw [←sub_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [mul_nonneg hC hlog,mul_nonneg hK.le hB]

/-- Clean gain on a fixed cutoff when the extension absorbs the logarithmic
error. In particular it applies to an extension by any fixed positive
fraction of the log-level on a compact shape range. -/
theorem ordinaryMain_extended_gain_fixed (S : ℝ) (hS : 4 ≤ S) :
    ∃ c > (0:ℝ), ∃ K > (0:ℝ), ∃ L0 > (0:ℝ), ∀ {s t : State}, s.Good → t.Good →
    s.σ = false → t.σ = false → L0 ≤ s.ell → s.ell ≤ t.ell → t.w = s.w →
    2 ≤ s.param → t.ell/log s.w ≤ S → K * (1+log s.ell) ≤ t.ell-s.ell →
    c*(t.ell-s.ell)/s.ell^2 ≤ ordinaryMain t - ordinaryMain s := by
  obtain ⟨k,hk,C,hC,L0,hL0,h⟩ := ordinaryMain_extended_gain S hS
  refine ⟨k/2,by positivity,2*C/k,by positivity,L0,hL0,?_⟩
  intro s t hs ht hσ hσ' hL hLR hw hpar hS' hstep
  have he := h (B₀:=0) hs ht hσ hσ' hL hLR hw.ge (by simp [hw]) hpar hS'
  apply le_trans _ he
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ hk] at hstep
  nlinarith only [hstep]

end Pass31
