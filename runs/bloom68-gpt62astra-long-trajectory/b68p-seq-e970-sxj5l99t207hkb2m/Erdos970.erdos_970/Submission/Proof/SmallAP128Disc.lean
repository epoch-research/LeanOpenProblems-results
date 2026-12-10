import Submission.Proof.SmallAP128Vertical
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

/-! An actual polylogarithmic bound on discs crossing the line Re s=1.
`analyticPart` omits a translated pure pole, so this bound holds for the
principal character too. -/
namespace Erdos970.Research.SmallAP128
open Finset Real Filter MeasureTheory DirichletCharacter Metric
open scoped Topology Classical
noncomputable section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def discScale (m : ℕ) : ℝ := 100+Real.log m

theorem analyticPart_diff {m : ℕ} (mp : 0 < m) {z : ℂ} (zp : 0 < z.re) : DifferentiableAt ℂ (analyticPart χ m) z := (DifferentiableAt.fun_sum (fun n (_ : n∈Ioc 0 m) => (LSeries.hasDerivAt_term (fun k : ℕ => χ k) n z).differentiableAt)).add (differentiableAt_id.mul (mellTail_diff χ mp zp))

private theorem A_ge (m : ℕ) : 100 ≤ discScale m := by dsimp [discScale]; linarith only [log_natCast_nonneg m]

theorem discPower {m n : ℕ} (np : 0 < n) (nm : n ≤ m) {s : ℂ} (band : |s.re-1| ≤ 1/discScale m) : (n:ℝ)^(1-s.re) ≤ 3 := by
  let A := discScale m; have ap : 0 < A := by linarith only [A_ge m]
  have hp := Nat.cast_pos (α:=ℝ).mpr np; have l := log_le_log hp (Nat.cast_le.mpr nm)
  rw [rpow_def_of_pos hp]; apply le_trans _ exp_one_lt_three.le; apply exp_le_exp.mpr
  have le : 1-s.re ≤ 1/A := by linarith only [(abs_le.mp band).1]
  apply (mul_le_mul_of_nonneg_left le (log_natCast_nonneg n)).trans
  rw [mul_one_div,div_le_one ap]; dsimp [A,discScale]; linarith only [l]

theorem analyticPart_cap {m : ℕ} (mp : 0 < m) {s : ℂ} (band : |s.re-1| ≤ 1/discScale m) (size : (2*q+1)*‖s‖ ≤ m) : ‖analyticPart χ m s‖ ≤ 4*discScale m := by
  let A := discScale m; have a := A_ge m; have ap : 0 < A := by linarith only [a]
  have r : 1/A ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [a]); have s2 : 1/2 ≤ s.re := by linarith only [(abs_le.mp band).1,r]
  have sp : 0 < s.re := by linarith only [s2]
  have mr := Nat.cast_pos (α:=ℝ).mpr mp
  have pr (n : ℕ) (np : 0 < n) (nm : n ≤ m) : (n:ℝ)^(-s.re) ≤ 3/(n:ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr np),←rpow_add_one (Nat.cast_ne_zero.mpr np.ne'),add_comm]; exact discPower np nm band
  have pc : ‖polyCut χ m s‖ ≤ 3*(1+log m) := by
    unfold polyCut; calc
      _ ≤ ∑ n∈Ioc 0 m,3*(n:ℝ)⁻¹ := norm_sum_le_of_le _ fun n hn => by
        have np := (mem_Ioc.mp hn).1; rw [LSeries.norm_term_eq,if_neg np.ne',div_eq_mul_inv,←rpow_neg (Nat.cast_nonneg n)]
        exact (mul_le_of_le_one_left (rpow_nonneg (Nat.cast_nonneg n) _) (χ.norm_le_one _)).trans ((pr n np (mem_Ioc.mp hn).2).trans_eq (div_eq_mul_inv ..))
      _ ≤ _ := by rw [←mul_sum,show ∑ n∈Ioc 0 m,(n:ℝ)⁻¹=(harmonic m:ℝ) by simp [harmonic_eq_sum_Icc,←Icc_add_one_left_eq_Ioc]]; gcongr; exact harmonic_le_one_add_log _
  have tail := mellTail_bound χ mp sp
  have bd : ‖s‖*‖mellTail χ m s‖ ≤ 6 := by
    apply (mul_le_mul_of_nonneg_left tail (norm_nonneg s)).trans
    calc _ = ((2*(q:ℝ)+1)*‖s‖)*(m:ℝ)^(-s.re)/s.re := by ring
         _ ≤ (m:ℝ)*(3/m)/s.re := div_le_div_of_nonneg_right (mul_le_mul size (pr m mp le_rfl) (rpow_nonneg mr.le _) mr.le) sp.le
         _ ≤ 6 := by rw [show (m:ℝ)*(3/m)=3 by field_simp,div_le_iff₀ sp]; linarith only [s2]
  unfold analyticPart; apply (norm_add_le ..).trans; rw [norm_mul]; dsimp [discScale]; linarith only [pc,bd,log_natCast_nonneg m]

private theorem local_parameters {m : ℕ} {c z : ℂ} (band : |c.re-1| ≤ 1/(4*discScale m)) (near : ‖z-c‖ ≤ 1/(4*discScale m)) :
    |z.re-1| ≤ 1/discScale m ∧ ‖z‖ ≤ ‖c‖+1 ∧ 0 < z.re := by
  let A := discScale m; have a := A_ge m; have ap : 0 < A := by linarith only [a]
  have e : 1/(4*A) = (1/A)/4 := by ring
  have sm : 1/A ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [a])
  have y := Complex.abs_re_le_norm (z-c); rw [Complex.sub_re] at y
  obtain ⟨lo,hi⟩ := abs_le.mp (y.trans near); obtain ⟨l,h⟩ := abs_le.mp band
  have b := norm_le_norm_sub_add z c; change _ ≤ 1/A ∧ _ ∧ _
  constructor
  · rw [abs_le]; constructor <;> linarith only [lo,hi,l,h,e,show 0 ≤ 1/A by positivity]
  · exact ⟨by linarith only [near,b,e,sm],by linarith only [lo,l,e,sm]⟩

theorem analyticPart_deriv_cap {m : ℕ} (mp : 0 < m) {c : ℂ} (band : |c.re-1| ≤ 1/(4*discScale m)) (size : (2*q+1)*(‖c‖+1) ≤ m) : ‖deriv (analyticPart χ m) c‖ ≤ 16*(discScale m)^2 := by
  let A := discScale m; let R := 1/(4*A); have ap : 0 < A := by linarith only [A_ge m]
  have rp : 0 < R := by dsimp [R]; positivity
  have d (z : ℂ) (hz : ‖z-c‖ ≤ R) := local_parameters band hz
  have df : DifferentiableOn ℂ (analyticPart χ m) (closedBall c R) := fun z hz => (analyticPart_diff χ mp (d z (mem_closedBall_iff_norm.mp hz)).2.2).differentiableWithinAt
  have bd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le rp (df.mono closure_ball_subset_closedBall).diffContOnCl (C:=4*A) (fun z hz => analyticPart_cap χ mp (d z (mem_sphere_iff_norm.mp hz).le).1 (le_trans (mul_le_mul_of_nonneg_left (d z (mem_sphere_iff_norm.mp hz).le).2.1 (by positivity)) size))
  exact bd.trans_eq (by dsimp [R,A]; field_simp; ring)

/-- Exact unscaled form, also at 1 for a nonprincipal character. -/
theorem L_eq_analyticPart {m : ℕ} (mp : 0 < m) (nt : χ≠1) {s : ℂ} (sp : 0 < s.re) : χ.LFunction s=analyticPart χ m s := by
  have atz (z : ℂ) (p : 0 < z.re) (z1 : z≠1) : χ.LFunction z=analyticPart χ m z := by
    have e := scaled_continuation χ mp p; simp only [scaledL,if_neg nt,charMean,χ.sum_eq_zero_of_ne_one nt,zero_div,zero_mul,add_zero] at e
    exact mul_left_cancel₀ (sub_ne_zero.mpr z1) e
  by_cases n1 : s=1
  · subst s; have lim : Tendsto χ.LFunction (𝓝[≠] (1:ℂ)) (𝓝 (χ.LFunction 1)) := (χ.differentiableAt_LFunction 1 (.inr nt)).continuousAt.continuousWithinAt
    apply tendsto_nhds_unique lim
    apply (analyticPart_diff χ mp sp).continuousAt.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds sp)] with z hn hp using (atz z hp hn).symm
  · exact atz s sp n1

end
end Erdos970.Research.SmallAP128
