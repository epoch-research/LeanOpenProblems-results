import Submission.Proof.SmallAP128Rounding

/-! Quantitative arithmetic Perron at a half-integral cutoff, WAY before any
contour shift. Both near- and far-integer bills are uniform in the modulus. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter Kernel DirichletCharacter
open scoped ArithmeticFunction Topology Classical
noncomputable section

def psiTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) := ∑ n∈Ioc 0 N,lambdaChar χ n

private theorem finite_support_sum (S : Finset ℕ) (f : ℕ → ℂ) : HasSum (fun n => if n∈S then f n else 0) (∑ n∈S,f n) := by
  rw [show (∑ n∈S,f n)=∑ n∈S,(if n∈S then f n else 0) from sum_congr rfl fun _ hn => (if_pos hn).symm]
  exact hasSum_sum_of_ne_finset_zero (s:=S) (f:=fun n => if n∈S then f n else 0) (fun n hn => if_neg hn)

/-- No contour or PNT hypothesis. `h` is the distance of the initial line to
one. Taking `h=1/log x` and `T=log^D x` gives O(x log^(2-D) x). -/
theorem perron_psi_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {N : ℕ} (np : 0 < N) {h T : ℝ} (hp : 0 < h) (hu : h ≤ 1) (tp : 0 < T) :
    let x := halfCut N; let c := 1+h
    ‖perronIntegral (fun s => -deriv χ.LFunction s/χ.LFunction s) x c T-psiTwist χ N‖  ≤ 
      (2*x^c/(π*T))*(6/h^2) + (8*x*log (2*x)/(π*T))*(4*(1+log (N+1:ℕ))) := by
  let x := halfCut N; let c := 1+h; let F := fun s => -deriv χ.LFunction s/χ.LFunction s
  let P := perronIntegral F x c T; let A := Ioc 0 N; let B := Ioc 0 (2*N+1)
  have Xp : 0 < x := by dsimp [x,halfCut]; positivity
  have c1 : 1 < c := by dsimp [c]; linarith
  have c2 : c ≤ 2 := by dsimp [c]; linarith
  have tw := mangoldt_perron χ Xp c1 T
  let w := fun n => ‖LSeries.term (lambdaChar χ) (c:ℂ) n‖
  let K := 2*x^c/(π*T); let G := 8*x*log (2*x)/(π*T)
  have xp1 : 1 ≤ x := by dsimp [x,halfCut]; linarith only [Nat.one_le_cast (α:=ℝ).mpr np]
  have gl : 0 ≤ G := by dsimp [G]; positivity [log_nonneg (by linarith only [xp1] : 1 ≤ 2*x)]
  let near := fun n : ℕ => if n∈B then |x-n|⁻¹ else 0
  have near0 (n : ℕ) : 0 ≤ near n := by dsimp [near]; positivity
  let err := fun n : ℕ => lambdaChar χ n*truncatedPerronKernel (x/n) c T - if n∈A then lambdaChar χ n else 0
  have isErr : HasSum err (P-psiTwist χ N) := tw.sub (finite_support_sum A _)
  have point (n : ℕ) : ‖err n‖  ≤  K*w n + G*near n := by
    rcases Nat.eq_zero_or_pos n with rfl|nz
    · simp [err,A,lambdaChar,K,w,G,near,B]
    have nr := Nat.cast_pos (α:=ℝ).mpr nz; have rat := div_pos Xp nr
    have diff : x≠(n:ℝ) := by
      dsimp [x,halfCut]; rcases le_or_gt n N with le|lt
      · linarith only [Nat.cast_le (α:=ℝ).mpr le]
      · have g := Nat.cast_le (α:=ℝ).mpr (Nat.succ_le_of_lt lt); push_cast at g; linarith only [g]
    have sharp : (if n∈A then lambdaChar χ n else 0) = lambdaChar χ n*perronStep (x/n) := by
      rcases le_or_gt n N with le|lt
      · rw [if_pos (mem_Ioc.mpr ⟨nz,le⟩),perronStep_of_one_lt ((one_lt_div nr).mpr (by dsimp [x,halfCut]; linarith only [Nat.cast_le (α:=ℝ).mpr le])),mul_one]
      · rw [if_neg (fun hn => lt.not_ge (mem_Ioc.mp hn).2),perronStep_of_lt_one ((div_lt_one nr).mpr (by dsimp [x,halfCut]; have g := Nat.cast_le (α:=ℝ).mpr (Nat.succ_le_of_lt lt); push_cast at g; linarith only [g])),mul_zero]
    have kernel := norm_truncatedPerronKernel_sub_step_le rat (by simpa [div_eq_one_iff_eq nr.ne'] using diff) (one_pos.trans c1) tp
    dsimp only [err]; rw [sharp,←mul_sub,norm_mul]; apply (mul_le_mul_of_nonneg_left kernel (norm_nonneg _)).trans
    have H := log_distance_bill Xp nr diff
    by_cases close : x/2 ≤ n ∧ (n:ℝ) ≤ 2*x
    · rw [if_pos close] at H
      have mem : n∈B := mem_Ioc.mpr ⟨nz,by have g := close.2; dsimp [x,halfCut] at g; exact_mod_cast (show (n:ℝ) ≤ 2*N+1 by linarith only [g])⟩
      rw [show near n=|x-n|⁻¹ by simp [near,mem]]
      have rat2 : x/n ≤ 2 := (div_le_iff₀ nr).mpr (by linarith only [close.1])
      have step : (x/n)^c ≤ 4 := (rpow_le_rpow rat.le rat2 (one_pos.trans c1).le).trans ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) c2).trans_eq (by norm_num [rpow_two]))
      have lc : ‖lambdaChar χ n‖ ≤ log (2*x) := by rw [lambdaChar,norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; exact ((mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans ArithmeticFunction.vonMangoldt_le_log).trans (log_le_log nr close.2)
      apply le_add_of_nonneg_of_le (mul_nonneg (by dsimp [K]; positivity) (norm_nonneg _))
      calc _ = (‖lambdaChar χ n‖*(x/n)^c)*(1/|log (x/n)|)/(π*T) := by ring
           _  ≤  (log (2*x)*4)*(2*x/|x-n|)/(π*T) := div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul lc step (rpow_nonneg rat.le _) ((norm_nonneg _).trans lc)) H (by positivity) (by positivity [((norm_nonneg _).trans lc)])) (by positivity)
           _ = _ := by dsimp [G]; ring
    · rw [if_neg close] at H; apply le_add_of_le_of_nonneg _ (mul_nonneg gl (near0 _))
      have eqn : ‖lambdaChar χ n‖*((x/n)^c/(π*T*|log (x/n)|)) = ((x^c/(π*T))*w n)*(1/|log (x/n)|) := by dsimp only [w]; rw [LSeries.norm_term_eq,if_neg nz.ne',Complex.ofReal_re,div_rpow Xp.le nr.le]; ring
      rw [eqn]; apply (mul_le_mul_of_nonneg_left H (by dsimp [w]; positivity)).trans_eq; dsimp [K]; ring
  have st : Summable w := (χ.LSeriesSummable_twist_vonMangoldt (s:=(c:ℂ)) c1).norm
  have fin : HasSum near (∑ n∈B,|x-n|⁻¹) := by
    rw [show ∑ n∈B, |x-n|⁻¹=∑ n∈B,near n from sum_congr rfl fun _ hn => (if_pos hn).symm]; exact hasSum_sum_of_ne_finset_zero (s:=B) (fun n hn => if_neg hn)
  have comp := (st.hasSum.mul_left K).add (fin.mul_left G)
  have cmp := Summable.tsum_le_tsum point isErr.summable.norm comp.summable
  rw [comp.tsum_eq] at cmp
  apply ((isErr.tsum_eq ▸ norm_tsum_le_tsum_norm isErr.summable.norm).trans cmp).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (mangoldt_right_bill χ hp hu) (by dsimp [K]; positivity)) (mul_le_mul_of_nonneg_left (halfCut_harmonic np) gl)

end
end Erdos970.Research.SmallAP128
