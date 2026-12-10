import Submission.Proof.SmallAP128Trim
import Submission.Proof.SmallAP128Quadratic

/-! One-factor real-variable Landau inequality. This tests genuine nonnegative
`ζ*χ` coefficients to the left of 1, not just positivity at `σ>1`. -/
namespace Erdos970.Research.SmallAP128
open Real Finset DirichletCharacter ArithmeticFunction Filter
open scoped Classical Topology ComplexOrder
noncomputable section

def weightAF (s : ℝ) (a : ArithmeticFunction ℂ) : ArithmeticFunction ℂ := ⟨fun n => (pweight s n:ℂ)*a n,by simp⟩

theorem weight_mul (s : ℝ) (a b : ArithmeticFunction ℂ) : weightAF s (a*b)=weightAF s a * weightAF s b := by
  ext n; simp only [weightAF,coe_mk,ArithmeticFunction.mul_apply,mul_sum]; apply sum_congr rfl; intro v hv
  have eqn := (Nat.mem_divisorsAntidiagonal.mp hv).1
  change (pweight s n:ℂ)*(a v.1*b v.2)=((pweight s v.1:ℂ)*a v.1)*((pweight s v.2:ℂ)*b v.2)
  rw [←eqn,pweight,Nat.cast_mul,mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),Complex.ofReal_mul]; unfold pweight; ring

private theorem period_char {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) {i : ℕ} (ip : 0 < i) : weightAF s (charAF χ) i=periodTerm χ s i := by simp [weightAF,periodTerm,toArithmeticFunction,ip.ne',Complex.real_smul]

theorem landau_positive {q : ℕ} (χ : DirichletCharacter ℂ q) (cq : χ^2=1) (s : ℝ) {X : ℕ} (xp : 0 < X) :
    1   ≤   (hyper (periodTerm χ s) (fun j => (pweight s j:ℂ)) X).re := by
  let z := (zeta : ArithmeticFunction ℂ)
  have eqn : ∑ n∈Ioc 0 X,weightAF s χ.zetaMul n = hyper (periodTerm χ s) (fun j => (pweight s j:ℂ)) X := by
    rw [zetaMul,mul_comm,weight_mul,sum_Ioc_mul_eq_sum_sum,hyper]; refine sum_congr rfl fun i hi => ?_
    rw [period_char χ s (mem_Ioc.mp hi).1]; congr 1; apply sum_congr rfl; intro j hj; simp [weightAF,(mem_Ioc.mp hj).1.ne']
  rw [←eqn,Complex.re_sum]; have hy (n : ℕ) : 0   ≤   (weightAF s χ.zetaMul n).re := (Complex.le_def.mp (mul_nonneg (Complex.zero_le_real.mpr (rpow_nonneg (Nat.cast_nonneg _) _)) (zetaMul_nonneg cq n))).1
  have h := single_le_sum (f:=fun n => (weightAF s χ.zetaMul n).re) (fun i _ => hy i) (mem_Ioc.mpr ⟨Nat.zero_lt_one,xp⟩)
  simpa [weightAF,pweight,χ.isMultiplicative_zetaMul.map_one] using h

theorem scalarZ_abs {d : ℝ} (dp : 0 < d) (du : d < 1) : |scalarZ (1-d)|  ≤  2/d := by
  have sp : 0 < 1-d := by linarith
  have sl : 1-d < 1 := by linarith
  have h := (scalarZ_spec sp sl).2 1 Nat.zero_lt_one
  have h1 : scalarSum (1-d) 1=1 := by simp [scalarSum,show Ioc (0:ℕ) 1={1} by decide]
  rw [h1,sub_sub_cancel,Nat.cast_one,one_rpow,one_rpow] at h
  rw [abs_le] at h ⊢; have non := one_div_nonneg.mpr dp.le
  constructor <;> linarith only [h.1,h.2,non,show (2:ℝ)/d=(1:ℝ)/d+1/d by ring, (le_div_iff₀ dp).mpr (by linarith only [du.le] : 1*d ≤ 1)]

/-- Explicit truncation estimate for the twisted positive convolution below 1. -/
theorem landau_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (nt : χ≠1) {d : ℝ} (dp : 0 < d) (du : d < 1) {M X : ℕ} (mp : 0 < M) (mx : M  ≤  X) :
    let s := 1-d; let Z := scalarZ s; let A := (X:ℝ)^d/d
    ‖hyper (periodTerm χ s) (fun j => (pweight s j:ℂ)) X - ((A:ℂ)*χ.LFunction 1+(Z:ℂ)*orderedL χ s)‖   ≤  
      scalarSum s X*(((M+1:ℕ):ℝ)^(-s)*(2*q)) + (2*M)*((X/M:ℕ):ℝ)^(-s) +
      A*(2*q/(M+1:ℕ)) + |Z| *(((M+1:ℕ):ℝ)^(-s)*(2*q)) := by
  let s := 1-d; let Z := scalarZ s; let A := (X:ℝ)^d/d
  let f := periodTerm χ s; let H := hyper f (fun j => (pweight s j:ℂ)) X
  have sp : 0 < s := sub_pos.mpr du; have sl : s < 1 := by dsimp [s]; linarith
  have xp := mp.trans_le mx; have Ap : 0  ≤  A := by dsimp [A]; positivity
  let R := fun i : ℕ => (scalarSum s (X/i):ℂ)
  have tr := hyper_trim χ nt sp (fun j => (pweight s j:ℂ)) mx (B:=scalarSum s X) (by simp [scalarSum,pweight,Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)])
  have scope (k : ℕ) : (∑ j∈Ioc 0 k,(pweight s j:ℂ))=(scalarSum s k:ℂ) := by simp [scalarSum,pweight,Complex.ofReal_sum]
  simp_rw [scope] at tr
  let g := fun i : ℕ => charCoeff χ i
  have row (i : ℕ) (hi : i∈Ioc 0 M) : ‖f i*R i-((A:ℂ)*g i+(Z:ℂ)*f i)‖  ≤  2*((X/M:ℕ):ℝ)^(-s) := by
    obtain ⟨ip,im⟩ := mem_Ioc.mp hi; have ix := im.trans mx
    have ir : (0:ℝ) < i := Nat.cast_pos.mpr ip; have y₀ := Nat.div_pos ix ip
    let y : ℝ := (X/i:ℕ); let z : ℝ := (X:ℝ)/i
    have y₁ := (scalarZ_spec sp sl).2 _ y₀
    have round := quotient_main dp du.le ip ix
    change |y^d-z^d|  ≤  d*y^(d-1) at round
    have zformula : |scalarSum s (X/i)-(z^d/d+Z)|   ≤   2*y^(-s) := by
      change |scalarSum s (X/i)-(y^(1-(1-d))/(1-(1-d))+Z)|  ≤  y^(-s) at y₁
      rw [sub_sub_cancel] at y₁
      have bill := (div_le_div_iff_of_pos_right dp).mpr round; rw [mul_div_cancel_left₀ _ dp.ne',←(abs_of_pos dp),←abs_div] at bill
      rw [abs_of_pos dp,show d-1= -s by dsimp [s]; ring] at bill
      rw [abs_le] at y₁ bill ⊢; rw [sub_div] at bill; constructor <;> linarith only [y₁.1,y₁.2,bill.1,bill.2]
    have ev : (pweight s i)*(z^d/d)=A/(i:ℝ) := by
      dsimp [pweight,z,A]; rw [div_rpow (Nat.cast_nonneg _) ir.le,show -s=d-1 by dsimp [s]; ring,rpow_sub_one ir.ne']; field_simp [(rpow_pos_of_pos ir d).ne']
    have eqn : f i*R i-((A:ℂ)*g i+(Z:ℂ)*f i)= f i*((scalarSum s (X/i)-(z^d/d+Z):ℝ):ℂ) := by
      simp only [Complex.ofReal_sub,Complex.ofReal_add,R]; rw [mul_sub,mul_add,sub_right_inj]; simp only [f,g,periodTerm,charCoeff,Complex.real_smul]
      have ec := congrArg Complex.ofReal ev; simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast] at ec ⊢; linear_combination -(χ i)*ec
    rw [eqn,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have fn : ‖f i‖  ≤  1 := (period_norm χ s i).trans (rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr ip) (by linarith))
    have ylo : X/M  ≤  X/i := Nat.div_le_div_left im ip
    exact (mul_le_of_le_one_left (abs_nonneg _) fn).trans (zformula.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.div_pos mx mp)) (Nat.cast_le.mpr ylo) (by linarith)) (by norm_num)))
  have rows := norm_sum_le_of_le (Ioc 0 M) row
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum] at rows
  have sc : ∑ i∈Ioc 0 M,f i=lpartial χ s M := rfl
  rw [sc] at rows; simp only [sum_const, Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at rows
  have ha := L_one_error χ nt M; rw [block_harmonic] at ha
  have hz := ordered_error χ nt sp M
  let P := (A:ℂ)*(∑ i∈Ioc 0 M,g i)+(Z:ℂ)*lpartial χ s M
  let target := (A:ℂ)*χ.LFunction 1+(Z:ℂ)*orderedL χ s
  have ender : ‖target-P‖  ≤  A*(2*q/(M+1:ℕ)) + |Z| *(((M+1:ℕ):ℝ)^(-s)*(2*q)) := by
    have eqn : target-P=(A:ℂ)*(χ.LFunction 1-∑ i∈Ioc 0 M,g i)+(Z:ℂ)*(orderedL χ s-lpartial χ s M) := by dsimp [target,P]; ring
    rw [eqn]; apply (norm_add_le ..).trans; simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Ap]
    exact add_le_add (mul_le_mul_of_nonneg_left ha Ap) (mul_le_mul_of_nonneg_left hz (abs_nonneg _))
  dsimp only; change ‖H-target‖  ≤  _
  have t := norm_sub_le_norm_sub_add_norm_sub H (∑ i∈Ioc 0 M,f i*R i) target
  have u := norm_sub_le_norm_sub_add_norm_sub (∑ i∈Ioc 0 M,f i*R i) P target
  rw [norm_sub_rev P] at u; change ‖H-_‖  ≤  _ at tr; change ‖(∑ i∈Ioc 0 M,f i*R i)-P‖  ≤  _ at rows
  linarith only [t,u,tr,rows,ender]

end
end Erdos970.Research.SmallAP128
