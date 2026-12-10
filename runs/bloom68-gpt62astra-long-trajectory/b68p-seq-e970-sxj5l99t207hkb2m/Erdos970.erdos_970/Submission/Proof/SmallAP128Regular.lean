import Submission.Proof.SmallAP128Disc
import Submission.Proof.SmallAP128Siegel

/-! Near the trivial pole use (s-1)L(s); away from it, the 3,4,1
product is taken for L(s) itself, not for the scaled function. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter Metric DirichletCharacter
open scoped Topology Classical
noncomputable section
variable {q : ℕ} [NeZero q]

def regularL (χ : DirichletCharacter ℂ q) := if χ=1 then LFunctionTrivChar₁ q else χ.LFunction

theorem regular_diff (χ : DirichletCharacter ℂ q) : Differentiable ℂ (regularL χ) := by
  by_cases h : χ=1
  · simpa [regularL,h] using differentiable_LFunctionTrivChar₁ q
  · simpa [regularL,h] using differentiable_LFunction h

theorem regular_near_center (χ : DirichletCharacter ℂ q) {m : ℕ} (mp : 0 < m) {s : ℂ} (bd : |s.re-1| ≤ 1/(4*discScale m)) (sz : (2*q+1)*(‖s‖+1) ≤ m) (near : ‖s-1‖ ≤ 1) : ‖deriv (regularL χ) s‖ ≤ 32*(discScale m)^2 := by
  let A := discScale m; have a : 100 ≤ A := by dsimp [A,discScale]; linarith only [log_natCast_nonneg m]
  have ap : 0 < A := by linarith
  let r := 1/(4*A); have rp : 0 < r := by dsimp [r]; positivity
  have r1 : r ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [a])
  have two : 2*r ≤ 1/A := by dsimp [r]; field_simp; linarith
  have sp : 0 < s.re := by linarith only [(abs_le.mp bd).1,r1]
  by_cases nt : χ=1
  · subst χ; have ds : regularL (1:DirichletCharacter ℂ q)=LFunctionTrivChar₁ q := if_pos rfl
    rw [ds]; apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le rp (differentiable_LFunctionTrivChar₁ q).diffContOnCl (C:=8*A) ?_).trans_eq (by dsimp [r]; field_simp; ring)
    intro z hz; have v := mem_sphere_iff_norm.mp hz; change ‖z-s‖=r at v
    have y := Complex.abs_re_le_norm (z-s); rw [Complex.sub_re,v] at y
    have b : |z.re-1| ≤ 1/A := (le_trans (by rw [show z.re-1=(z.re-s.re)+(s.re-1) by ring]; exact abs_add_le ..) (add_le_add y bd)).trans (by simpa only [two_mul] using two)
    have zp : 0 < z.re := by linarith only [(abs_le.mp y).1,(abs_le.mp bd).1,show 2*r ≤ 1/2 by apply two.trans; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [a])]
    have zs := norm_le_norm_sub_add z s; rw [v] at zs
    have size := (mul_le_mul_of_nonneg_left (show ‖z‖ ≤ ‖s‖+1 by linarith only [r1,zs]) (show 0 ≤ 2*(q:ℝ)+1 by positivity)).trans sz
    have e := scaled_continuation (1:DirichletCharacter ℂ q) mp zp; rw [scaledL,if_pos rfl] at e
    rw [e]; apply (norm_add_le ..).trans; simp only [norm_mul,Complex.norm_natCast_cpow_of_pos mp,Complex.sub_re,Complex.one_re]
    have zn := norm_sub_le_norm_sub_add_norm_sub z s 1; rw [v] at zn
    have pol := analyticPart_cap (1:DirichletCharacter ℂ q) mp b size
    have pow := discPower mp le_rfl b
    apply (add_le_add (mul_le_mul (by linarith only [zn,r1,near] : ‖z-1‖ ≤ 3/2) pol (norm_nonneg _) (by norm_num)) (mul_le_mul (charMean_bound _) pow (rpow_nonneg (Nat.cast_nonneg _) _) zero_le_one)).trans
    change 3/2*(4*A)+1*3 ≤ 8*A; linarith only [a]
  · have h : regularL χ =ᶠ[𝓝 s] analyticPart χ m := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds sp] with z hz; simpa [regularL,nt] using L_eq_analyticPart χ mp nt hz
    rw [h.deriv_eq]; exact (analyticPart_deriv_cap χ mp bd sz).trans (by nlinarith only [sq_nonneg A])

/-- The regularized principal value at 1 also has an inverse-polylog lower bound. -/
theorem principal_value_one : 1 ≤ ‖regularL (1:DirichletCharacter ℂ q) 1‖*(1+log q)^2 := by
  have u := euler_reverse_cost (m:=q) (1:DirichletCharacter ℂ 1)
  simpa [regularL,LFunctionTrivChar₁,MulChar.one_apply (R':=ℂ) (isUnit_of_subsingleton _)] using u

/-- The same ineffective threshold works for *all* q≤Q, including bounded q,
and for a principal character after pole cancellation. -/
theorem window_value {e : ℝ} (ep : 0 < e) : ∀ᶠ Q : ℝ in atTop, ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ Q → ∀ χ : DirichletCharacter ℂ q, Q^(-e) ≤ ‖regularL χ 1‖ := by
  obtain ⟨M,th⟩ := eventually_atTop.mp (siegel_value ep)
  let V (q : ℕ) := if h : 0 < q then ∑ χ : DirichletCharacter ℂ q, (@regularL q ⟨h.ne'⟩ χ 1 |> norm)⁻¹ else 0
  let K := 1+∑ q∈range M,V q
  have ved (n : ℕ) : 0 ≤ V n := by dsimp only [V]; split_ifs <;> positivity
  have bill := (isLittleO_log_rpow_rpow_atTop (2:ℝ) ep).bound (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [eventually_gt_atTop (1:ℝ), (tendsto_rpow_atTop ep).eventually_ge_atTop K,tendsto_log_atTop.eventually_ge_atTop 1,bill] with Q big hk logbig raw
  have qp := zero_lt_one.trans big; intro q iq qq χ; have qpos := Nat.cast_pos (α:=ℝ).mpr (NeZero.pos q)
  rw [rpow_neg qp.le,←one_div]; apply (div_le_iff₀ (rpow_pos_of_pos qp _)).mpr
  by_cases nt : χ=1
  · subst χ; apply (principal_value_one (q:=q)).trans; gcongr; have l := log_le_log qpos qq
    simp only [rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (rpow_nonneg qp.le _)] at raw
    calc (1+log q)^2 ≤ (2*log Q)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [l,logbig]) 2
         _ ≤ Q^e := by nlinarith only [raw]
  · by_cases large : M ≤ q
    · have u := th q large χ nt; rw [rpow_neg qpos.le,←one_div,div_le_iff₀ (rpow_pos_of_pos qpos _)] at u
      exact u.trans (mul_le_mul (by simp [regularL,nt]) (rpow_le_rpow qpos.le qq ep.le) (rpow_nonneg qpos.le _) (norm_nonneg _))
    · have cc : (‖regularL χ 1‖)⁻¹ ≤ K := by
        have s : ‖regularL χ 1‖⁻¹ ≤ V q := by dsimp only [V]; rw [dif_pos (NeZero.pos q)]; exact single_le_sum (f:=fun ψ : DirichletCharacter ℂ q => ‖regularL ψ 1‖⁻¹) (fun _ _ => by positivity) (mem_univ χ)
        have k := single_le_sum (f:=V) (fun n _ => ved n) (mem_range.mpr (lt_of_not_ge large)); dsimp only [K]; linarith only [s,k]
      have pos : 0 < ‖regularL χ 1‖ := by simpa [regularL,nt] using norm_pos_iff.mpr (χ.LFunction_apply_one_ne_zero nt)
      rw [←one_div,div_le_iff₀ pos] at cc
      calc 1 ≤ ‖regularL χ 1‖*K := cc.trans_eq (mul_comm ..)
           _ ≤ _ := mul_le_mul_of_nonneg_left hk pos.le

end
end Erdos970.Research.SmallAP128
