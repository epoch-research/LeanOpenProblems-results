import Submission.Proof.MomentTowerModel

/-! # The square image at any order

Extend the polynomial on every square up to a *fixed common* top `U`.
All terms newly introduced at a node `0 ≤ u ≤ U` have `2 log m > u`;
their absolute sum costs a single log-moment of the square measure, not a
power of the top height. -/
namespace Erdos970.Research.Brun.Edge.Parity.Tower
open Finset Real Polynomial
open scoped Polynomial
noncomputable section

private def major (j m : ℕ) := squareWeight m * basis j (2*log m)

private theorem major_nonneg (j m : ℕ) : 0 ≤ major j m := by unfold major squareWeight basis; positivity

private theorem summable_major (j : ℕ) : Summable (major j) := by
  have h := (summable_nat_rpow.mpr (by norm_num : (1/2:ℝ)-2 < -1)).mul_left ((4:ℝ)^j)
  apply Summable.of_nonneg_of_le (major_nonneg j) _ h
  intro m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [major,squareWeight]; positivity
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hx : 0 ≤ log m * (1/2:ℝ) := by positivity
  have hpow := Real.pow_div_factorial_le_exp _ hx j
  rw [← rpow_def_of_pos hmR] at hpow
  have hs : basis j (2*log m) = (4:ℝ)^j * ((log m * (1/2:ℝ))^j / (j.factorial:ℝ)) := by
    rw [← mul_div_assoc, ← mul_pow]; unfold basis; ring
  rw [show (1/2:ℝ)-2 = 1/2-((2:ℕ):ℝ) by norm_num, rpow_sub_natCast hmR.ne', major, hs]
  calc _ ≤ squareWeight m * ((4:ℝ)^j * ((m:ℝ)^(1/2:ℝ))) := by gcongr; exact squareWeight_nonneg m
       _ = _ := by unfold squareWeight; ring

theorem fits_squares (j : ℕ) : Fits j (squareMoment j) := by
  classical
  refine ⟨∑' m, major j m, fun U => ?_⟩
  let P := fun m : ℕ => C (squareWeight m / (j.factorial:ℝ)) * (X - C (2*log m)) ^ j
  have hd (m : ℕ) : (P m).natDegree ≤ j := by
    apply (natDegree_C_mul_le ..).trans
    have h₁ : (X - C (2*log m) : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by rw [natDegree_C]; decide))
    simpa using natDegree_pow_le_of_le j h₁
  refine ⟨∑ m ∈ roots U, P m, natDegree_sum_le_of_forall_le _ _ (fun m _ => hd m), fun u hu huU => ?_⟩
  let F := fun m : ℕ => squareWeight m * basis j (u-2*log m)
  have hev (m) : (P m).eval u = F m := by simp only [P,F,eval_mul,eval_C,eval_pow,eval_sub,eval_X,basis]; ring
  have hsub : roots u ⊆ roots U := fun m hm => mem_roots.mpr ⟨(mem_roots.mp hm).1,(mem_roots.mp hm).2.trans huU⟩
  rw [eval_finsetSum]; simp_rw [hev]
  change |(∑ m ∈ roots u, F m) - ∑ m ∈ roots U, F m| ≤ _
  rw [abs_sub_comm, ← sum_sdiff (f := F) hsub, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := major j) (fun m hm => ?_)).trans
    ((summable_major j).sum_le_tsum _ (fun m _ => major_nonneg j m)))
  have hm₀ := (mem_roots.mp (mem_sdiff.mp hm).1).1
  have hlt : u < 2*log m := lt_of_not_ge fun hn => (mem_sdiff.mp hm).2 (mem_roots.mpr ⟨hm₀,hn⟩)
  simp only [F,major,abs_mul,abs_of_nonneg (squareWeight_nonneg m),basis,abs_div,abs_pow,
    abs_of_neg (sub_neg.mpr hlt),abs_of_nonneg (Nat.cast_nonneg j.factorial : (0:ℝ) ≤ ↑j.factorial)]
  apply mul_le_mul_of_nonneg_left _ (squareWeight_nonneg m)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by linarith) (by linarith)

/-- In particular the degree-`j+1` density term vanishes. -/
theorem lam_fits (j : ℕ) : Fits j (L j) := by
  apply (by simpa only [zero_mul,sub_zero] using invert_all lam 0 1 lam_prefix (j := j))
  · exact Fits.bdd 2 (fun u _ => L_zero_bound u)
  · intro i; simp_rw [lam_image]; exact (fits_squares i).mono (Nat.le_succ i)

end
end Erdos970.Research.Brun.Edge.Parity.Tower
