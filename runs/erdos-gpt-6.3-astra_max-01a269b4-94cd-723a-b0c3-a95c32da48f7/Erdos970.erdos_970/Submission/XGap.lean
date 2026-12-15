import Submission.ShellDef
import Submission.PrEstCount

/-!
# Improvement at an odd leaf

The reference count includes two copies of every prime in `(p,y]`. The cost
of dropping the smaller primes is at most two units of `y / (log y)^2`.
The extra denominator in the local bound saves at least `h` such units.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

private lemma leaf_gap_algebra {y u h : ℝ} (hy : 0 < y) (hh : 100 ≤ h) (hu : h ≤ u)
    (he : 1 ≤ y / u^2) :
    h/2 * y / u^2 ≤ 2 * (y/u) - 6 * (y/u^2) - 2*(y+1)/(u+h) := by
  have hh0 : 0 < h := by linarith
  have hu0 := hh0.trans_le hu
  have hsave : h * (y/u^2) ≤ 2 * (y/u) - 2*y/(u+h) := by
    calc
      _ = 2*h*y / (u*(u+u)) := by field_simp; ring
      _ ≤ 2*h*y / (u*(u+h)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (add_le_add_right hu _) hu0.le
      _ = _ := by field_simp; ring
  have hcost : 2/(u+h) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have habsorb : 8 * (y/u^2) ≤ h/2 * (y/u^2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [mul_add, mul_one, add_div, mul_div_assoc]
  linarith only [he, hsave, hcost, habsorb]

theorem leaf_gap : LeafGap := by
  filter_upwards [pc, eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually
    (isLittleO_log_id_atTop.bound (show (0:ℝ) < 0.025 by norm_num))] with y hc hy hs
  intro p hp hlo hhi h j y' hh hu hj hyy hyy'
  have hy0 := zero_lt_one.trans hy
  have hl := log_pos hy
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 := zero_lt_one.trans_le hp1
  -- The upper log bound puts the cutoff below the prime count error scale.
  have hs' : log (log y) ≤ 0.025 * log y := by
    apply (le_abs_self _).trans
    simpa only [id_eq, Real.norm_eq_abs, abs_of_pos hl] using hs
  have hsmall : (p:ℝ) ≤ y / (log y)^2 := by
    rw [le_div_iff₀ (by positivity)]
    apply (log_le_log_iff (by positivity) hy0).mp
    rw [log_mul hp0.ne' (by positivity), log_pow]
    push_cast
    linarith only [hhi, hs']
  have hpy : (p:ℝ) ≤ y := (log_le_log_iff hp0 hy0).mp (by linarith only [hl, hhi])
  have hyp : y < (p:ℝ)^2 := by
    apply (log_lt_log_iff hy0 (by positivity)).mp
    rw [log_pow]
    push_cast
    linarith only [hl, hlo]
  have hcard : ((pr 0 p).card:ℝ) ≤ p := by
    have hsub : pr 0 p ⊆ seg p := fun q hq ↦
      mem_seg.mpr ⟨(mem_pr.mp hq).1.pos, (mem_pr.mp hq).2.2⟩
    have h := card_le_card hsub
    rw [ColAux.card_seg, Nat.floor_natCast] at h
    exact_mod_cast h
  have hsplit := PrEst.sum_pr_split (fun _ ↦ (1:ℝ)) hp0.le hpy
  simp only [sum_const, nsmul_eq_mul, mul_one] at hsplit
  have href : 2 * (y/log y) - 6 * (y/(log y)^2) ≤ ref y false p := by
    have hlow := hc.1
    rw [mul_div_assoc] at hlow
    linarith only [hlow, hsplit, hcard, hsmall, ref_false hyp]
  have hcol : y' / (log y'/2 + j) ≤ 2*(y+1)/(log y+h) := by
    calc
      _ ≤ (y+1) / ((log y+h)/2) := by
        apply div_le_div₀ (by linarith) hyy' (by linarith)
        linarith only [hj, log_le_log hy0 hyy]
      _ = _ := by rw [div_div_eq_mul_div, mul_comm]
  exact (leaf_gap_algebra hy0 hh hu (hp1.trans hsmall)).trans (sub_le_sub href hcol)

end E970.Tree
