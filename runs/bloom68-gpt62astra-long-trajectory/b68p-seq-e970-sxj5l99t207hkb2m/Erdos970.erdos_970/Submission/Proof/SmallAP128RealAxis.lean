import Submission.Proof.SmallAP128Weights

/-! Quantitative real-axis control. The 3-4-1 Euler product in mathlib is
strong enough on this axis for inverse-logarithmic lower bounds, except
when the square of the character is principal. No zero-free region used. -/
namespace Erdos970.Research.SmallAP128
open Finset Real Filter MeasureTheory
open scoped Topology
noncomputable section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

omit [NeZero q] in
private theorem smul_weight_bound {w W : ℕ → ℝ} {m : ℕ} (bd : ∀ i∈Ioc 0 m, |w i|≤W i) :
    ‖block χ w 0 m‖ ≤ ∑ i∈Ioc 0 m, W i := by
  unfold block; apply norm_sum_le_of_le; intro i hi
  rw [norm_smul,Real.norm_eq_abs]; exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans (bd i hi)

omit [NeZero q] in
private theorem right_partial_cap {s : ℝ} (hs : 1 ≤ s) (m : ℕ) : ‖lpartial χ s m‖ ≤ 1+log m := by
  have step (k : ℕ) (hk : k∈Ioc 0 m) : |(k:ℝ)^(-s)| ≤ (k:ℝ)⁻¹ := by
    rw [abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _),←rpow_neg_one]; exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (mem_Ioc.mp hk).1) (by linarith)
  apply (smul_weight_bound χ step).trans
  simpa [harmonic_eq_sum_Icc,←Icc_add_one_left_eq_Ioc] using harmonic_le_one_add_log m

/-- A nonprincipal `L(σ,χ)` is at most `3+log q` on the entire real ray `σ>1`. -/
theorem right_nonprincipal_cap (hχ : χ≠1) {s : ℝ} (hs : 1<s) : ‖χ.LFunction s‖ ≤ 3+log q := by
  have frac : (2:ℝ)*q/(q+1:ℕ) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  linarith only [norm_le_norm_sub_add (χ.LFunction s) (lpartial χ s q), (L_right_error χ hχ hs q).trans frac, right_partial_cap χ hs.le q]

/-- Uniform over the character and its modulus. Only a simple real integral is needed. -/
theorem right_absolute_cap {s : ℝ} (hs : 1<s) : ‖χ.LFunction s‖ ≤ 1+1/(s-1) := by
  apply le_of_tendsto (lpartial_tendsto χ hs).norm
  filter_upwards [eventually_ge_atTop 1] with n hn
  have neg : -s < -1 := by linarith
  let f := fun t : ℝ => t ^ (-s)
  have ha : AntitoneOn f (Set.Icc ((1:ℕ):ℝ) (n:ℝ)) := fun _ hx _ _ hxy => rpow_le_rpow_of_nonpos ((by norm_num : (0:ℝ)<((1:ℕ):ℝ)).trans_le hx.1) hxy (by linarith)
  have h := ha.sum_Ico_le_integral (integrableOn_Ioi_rpow_of_lt neg (by simp : 0<((1:ℕ):ℝ))) (fun t ht => rpow_nonneg (le_of_lt ((by norm_num : (0:ℝ)<((1:ℕ):ℝ)).trans ht)) _)
  change (∑ k∈Ico 1 n,f (k+1:ℕ)) ≤ _ at h
  rw [sum_Ico_add' (fun k : ℕ => f k) 1 n 1] at h
  simp only [Ico_add_one_right_eq_Icc] at h
  norm_num only [Nat.cast_one, Nat.reduceAdd] at h
  change ∑ k∈Icc 2 n,f k ≤ ∫ t in Set.Ioi (1:ℝ), t^(-s) at h
  rw [integral_Ioi_rpow_of_lt neg one_pos,one_rpow] at h
  have one : Ioc (0:ℕ) 1={1} := by decide
  have row := smul_weight_bound χ (w:=fun k => f k) (W:=fun k => f k) (m:=n) (fun k _ => (abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg k) _)).le)
  rw [←sum_Ioc_consecutive (fun k : ℕ => f k) (Nat.zero_le 1) hn,one,sum_singleton,← Icc_add_one_left_eq_Ioc] at row
  have f1 : f 1 = 1 := by simp [f]
  have ee : -(1:ℝ)/(-s+1)=1/(s-1) := by rw [show -s+1= -(s-1) by ring,neg_div_neg_eq]
  norm_num only [Nat.cast_one,Nat.reduceAdd] at row; rw [f1] at row; rw [ee] at h
  exact row.trans (add_le_add le_rfl h)

private theorem shift_weight {x h : ℝ} (hx : 1≤x) (hp : 0<h) :
    |x^(-(1+h)) - x⁻¹| ≤ h * (log x/x) := by
  have xp : 0<x := zero_lt_one.trans_le hx
  have lge := log_nonneg hx
  rw [show -(1+h) = -1 + -h by ring,rpow_add xp,rpow_neg_one,←mul_sub_one,abs_mul,abs_of_nonneg (inv_nonneg.mpr xp.le),rpow_def_of_pos xp]
  have le : exp (log x*(-h)) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos lge (neg_nonpos.mpr hp.le))
  rw [abs_of_nonpos (sub_nonpos.mpr le)]
  have t := add_one_le_exp (log x*(-h)); calc
    _ ≤ x⁻¹*(h*log x) := mul_le_mul_of_nonneg_left (by linarith only [t]) (inv_nonneg.mpr xp.le)
    _ = _ := by ring

/-- Elementary finite truncation bound for a small real shift. Both endpoint
truncations are uniform in σ, and the finite middle comparison uses `1-e⁻ᵘ ≤ u`. -/
theorem L_shift (hχ : χ≠1) {h : ℝ} (hp : 0<h) (m : ℕ) :
    ‖χ.LFunction (1+(h:ℂ)) - χ.LFunction 1‖ ≤ 4*q/(m+1:ℕ)+h*((1+log m)*log m) := by
  have hs : 1<1+h := by linarith
  have u := L_right_error χ hχ hs m; push_cast at u
  have v := L_one_error χ hχ m
  let v₀ := block χ (fun k => (k:ℝ)⁻¹) 0 m
  have eqn : lpartial χ (1+h) m-v₀=block χ (fun k => (k:ℝ)^(-(1+h))-(k:ℝ)⁻¹) 0 m := by
    simp only [lpartial,block,v₀,sub_smul,sum_sub_distrib]
  have close := smul_weight_bound χ (W:=fun k => h*(log m*(k:ℝ)⁻¹)) (m:=m) (w:=fun k => (k:ℝ)^(-(1+h))-(k:ℝ)⁻¹) (fun k hk => by
    have kpos := (mem_Ioc.mp hk).1; have t := shift_weight (Nat.one_le_cast.mpr kpos) hp
    rw [div_eq_mul_inv] at t
    exact t.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (log_le_log (Nat.cast_pos.mpr kpos) (Nat.cast_le.mpr (mem_Ioc.mp hk).2)) (by positivity)) hp.le))
  rw [←mul_sum,←mul_sum,show (∑ i∈Ioc 0 m,(i:ℝ)⁻¹)=(harmonic m:ℝ) by simp [harmonic_eq_sum_Icc,←Icc_add_one_left_eq_Ioc],←eqn] at close
  have bill := (norm_sub_le_norm_sub_add_norm_sub (χ.LFunction (1+(h:ℂ))) (lpartial χ (1+h) m) (χ.LFunction 1)).trans (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub (lpartial χ (1+h) m) v₀ (χ.LFunction 1)))
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log m) (log_natCast_nonneg m)) hp.le
  rw [norm_sub_rev v₀] at bill
  change ‖χ.LFunction 1 - v₀‖ ≤ _ at v
  push_cast at v ⊢
  exact bill.trans ((add_le_add u (add_le_add (close.trans hh) v)).trans_eq (by ring))

end
end Erdos970.Research.SmallAP128
