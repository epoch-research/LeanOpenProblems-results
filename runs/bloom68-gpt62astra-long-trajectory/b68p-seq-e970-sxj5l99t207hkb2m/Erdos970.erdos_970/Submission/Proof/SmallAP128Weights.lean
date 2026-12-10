import Submission.Proof.SmallAP128Convolution
import Submission.Proof.SmallAP128Period

/-! Explicit uniform bounds for partial harmonic/logarithmic twists;
the nonprincipal tail is bounded by complete periods, not by absolute summation. -/
namespace Erdos970.Research.SmallAP128
open Real Finset
noncomputable section

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def conductorLog (q : ℕ) : ℝ := 10+log q

theorem conductorLog_ge (q : ℕ) : 10 ≤ conductorLog q := by dsimp [conductorLog]; linarith only [log_natCast_nonneg q]

omit [NeZero q] in
theorem block_harmonic (m : ℕ) : block χ (fun k => (k:ℝ)⁻¹) 0 m = ∑ k∈Ioc 0 m,charCoeff χ k := by
  unfold block; refine sum_congr rfl fun k _ => ?_; simp only [charCoeff,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]

omit [NeZero q] in
private theorem logBlock (m n : ℕ) : block χ (fun k => log k/(k:ℝ)) m n = ∑ k∈Ioc m n, charCoeff χ k*(log k:ℂ) := by
  unfold block; refine sum_congr rfl fun k _ => ?_; simp only [charCoeff,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast]; ring

omit [NeZero q] in
theorem harmonic_raw_bound (n : ℕ) : ‖∑ k∈Ioc 0 n,charCoeff χ k‖ ≤ 1+log n := by
  have hd (k : ℕ) : ‖charCoeff χ k‖ ≤ (k:ℝ)⁻¹ := by
    rw [charCoeff,norm_div,Complex.norm_natCast,←one_div]; gcongr; exact χ.norm_le_one _
  calc _ ≤ ∑ k∈Ioc 0 n,(k:ℝ)⁻¹ := norm_sum_le_of_le _ (fun i _ => hd i)
       _ = (harmonic n:ℝ) := by simp [harmonic_eq_sum_Icc,←Icc_add_one_left_eq_Ioc]
       _ ≤ _ := harmonic_le_one_add_log n

/-- In particular, this bound does not worsen for a large truncation point. -/
theorem L_norm_bound (hχ : χ≠1) : ‖χ.LFunction 1‖ ≤ 3+log q := by
  let S := ∑ k∈Ioc 0 q, charCoeff χ k
  have tr := L_one_error χ hχ q; rw [block_harmonic] at tr
  have frac : (2:ℝ)*q/(q+1:ℕ) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  linarith only [norm_le_norm_sub_add (χ.LFunction 1) S,tr.trans frac,harmonic_raw_bound χ q]

omit [NeZero q] in
theorem log_raw_bound (n : ℕ) : ‖∑ k∈Ioc 0 n, charCoeff χ k*(log k:ℂ)‖ ≤ (1+log n)*log n := by
  have hd (k : ℕ) (hk : k∈Ioc 0 n) : ‖charCoeff χ k*(log k:ℂ)‖ ≤ (k:ℝ)⁻¹*log n := by
    rw [charCoeff,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg (log_natCast_nonneg k),←one_div (k:ℝ)]
    apply mul_le_mul (div_le_div_of_nonneg_right (χ.norm_le_one _) (Nat.cast_nonneg _)) (log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hk).1) (Nat.cast_le.mpr (mem_Ioc.mp hk).2)) (log_natCast_nonneg _) (by positivity)
  apply (norm_sum_le_of_le _ hd).trans
  rw [←sum_mul,show ∑ k∈Ioc 0 n,(k:ℝ)⁻¹=(harmonic n:ℝ) by simp [harmonic_eq_sum_Icc,←Icc_add_one_left_eq_Ioc]]
  exact mul_le_mul_of_nonneg_right (harmonic_le_one_add_log n) (log_natCast_nonneg n)

/-- `O(log²(2q))` for the partial sums of `χ(n) log n / n`, at *every* cutoff. -/
theorem log_twist_bound (hχ : χ≠1) (n : ℕ) :
    ‖∑ k∈Ioc 0 n,charCoeff χ k*(log k:ℂ)‖ ≤ (conductorLog q)^2 := by
  let K := q+3
  have qp : 0<q := NeZero.pos q; have qr : (1:ℝ)≤q := Nat.one_le_cast.mpr qp
  have logK : log (K+1:ℕ) ≤ log q +4 := by
    have h : ((K+1:ℕ):ℝ)≤q*(5:ℝ) := by dsimp only [K]; push_cast; linarith
    apply (log_le_log (by positivity) h).trans
    rw [log_mul (Nat.cast_ne_zero.mpr qp.ne') (by norm_num : (5:ℝ)≠0)]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
  have pre (t : ℕ) (ht : t≤K) : ‖∑ k∈Ioc 0 t,charCoeff χ k*(log k:ℂ)‖ ≤ (1+(log q+4))*(log q+4) := by
    have lt' : log t ≤ log q+4 := by
      rcases Nat.eq_zero_or_pos t with rfl|tp
      · simp only [Nat.cast_zero,log_zero]; linarith only [log_natCast_nonneg q]
      · exact (log_le_log (Nat.cast_pos.mpr tp) (Nat.cast_le.mpr (ht.trans (Nat.le_succ _)))).trans logK
    apply (log_raw_bound χ t).trans; gcongr
  by_cases hn : n≤K
  · exact (pre n hn).trans (by dsimp [conductorLog]; nlinarith only [log_natCast_nonneg q])
  have big (a : ℕ) (ha : K+1≤a) : Real.exp 1 ≤ a := exp_one_lt_three.le.trans (by dsimp only [K] at ha; exact_mod_cast (show 3≤a by omega))
  have bd := block_cap χ hχ (w:=fun k => log k/(k:ℝ)) K n (fun k _ => by positivity) (fun _ ha _ hb ab => log_div_self_antitoneOn (big _ ha) (big _ hb) (Nat.cast_le.mpr ab))
  rw [logBlock] at bd
  have price : log (K+1:ℕ) / (K+1:ℕ) * (2*(q:ℝ)) ≤ 2*log (K+1:ℕ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have u : (q:ℝ)≤(K+1:ℕ) := by dsimp only [K]; push_cast; linarith
    nlinarith only [mul_le_mul_of_nonneg_left u (log_natCast_nonneg (K+1))]
  rw [←sum_Ioc_consecutive (fun k : ℕ => charCoeff χ k*(log k:ℂ)) (Nat.zero_le K) (le_of_not_ge hn)]
  exact (norm_add_le ..).trans (by dsimp [conductorLog]; nlinarith only [pre K le_rfl,bd.trans price,logK,log_natCast_nonneg q])

end
end Erdos970.Research.SmallAP128
