import Submission.Proof.SmallAP128Subone

/-! Nonnegative Dirichlet coefficients for the one- and three-character
real-axis products; this includes primes dividing either modulus. -/
namespace Erdos970.Research.SmallAP128
open Real Finset DirichletCharacter ArithmeticFunction
open scoped ComplexOrder Classical
noncomputable section

abbrev charAF {q : ℕ} (χ : DirichletCharacter ℂ q) := toArithmeticFunction (fun n : ℕ => χ n)

theorem quad_sum_nonneg {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hc : χ^2=1) (hd : ψ^2=1) (n : ℕ) :
    0  ≤  ((zeta : ArithmeticFunction ℂ)*charAF χ*charAF ψ*
      (toArithmeticFunction (fun k : ℕ => χ k*ψ k))) n := by
  let a := charAF χ; let b := charAF ψ; let c := toArithmeticFunction (fun k : ℕ => χ k*ψ k)
  let f := (zeta : ArithmeticFunction ℂ)*a*b*c
  have cm : c.IsMultiplicative := by
    refine ⟨by simp [c,toArithmeticFunction],fun {i j} cop => ?_⟩
    rcases eq_or_ne i 0 with rfl|ip
    · simp
    rcases eq_or_ne j 0 with rfl|jp
    · simp
    simp [c,toArithmeticFunction,ip,jp]; ring
  have fm : f.IsMultiplicative := ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul (isMultiplicative_toArithmeticFunction ψ)).mul cm
  rcases eq_or_ne n 0 with rfl|nz
  · simp
  change 0 ≤ f n; rw [fm.multiplicative_factorization _ nz]; apply prod_nonneg; intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp; let k := n.factorization p
  have cc := MulChar.isQuadratic_iff_sq_eq_one.mpr hc (p:ZMod q); have dd := MulChar.isQuadratic_iff_sq_eq_one.mpr hd (p:ZMod r)
  have conv (g h : ArithmeticFunction ℂ) (j : ℕ) : (g*h) (p^j)=∑ i∈range (j+1),g (p^i)*h (p^(j-i)) := by
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i t => g i*h t),Nat.sum_divisors_prime_pow pp]; refine sum_congr rfl fun i hi => ?_; rw [←Nat.pow_sub_mul_pow p (by simpa only [mem_range,Nat.lt_succ_iff] using hi : i ≤ j),Nat.mul_div_cancel _ (pow_pos pp.pos _)]
  have zp (j : ℕ) : (zeta : ArithmeticFunction ℂ) (p^j)=1 := by simp [pp.ne_zero]
  have ap (j : ℕ) : a (p^j)=χ p ^ j := by simp [a,toArithmeticFunction,pp.ne_zero]
  have bp (j : ℕ) : b (p^j)=ψ p ^ j := by simp [b,toArithmeticFunction,pp.ne_zero]
  have cp (j : ℕ) : c (p^j)=(χ p*ψ p)^j := by simp [c,toArithmeticFunction,pp.ne_zero,mul_pow]
  -- Pair the four generators so each adjacent pair has nonnegative local coefficients.
  have pospair (g h : ArithmeticFunction ℂ) (gu : ∀ j, g (p^j)=1) (hu : ∀ j, h (p^j)=(-1:ℂ)^j) (j : ℕ) : 0 ≤ (g*h) (p^j) := by
    rw [mul_comm,conv]; simp_rw [hu,gu,mul_one]; rw [neg_one_geom_sum]; split_ifs <;> simp
  have pairz (g h : ArithmeticFunction ℂ) (gg : ∀ j,0 ≤ g (p^j)) (hh : ∀ j,0 ≤ h (p^j)) (j : ℕ) : 0 ≤ (g*h) (p^j) := by rw [conv]; exact sum_nonneg fun i _ => mul_nonneg (gg _) (hh _)
  have comb (g h i t : ArithmeticFunction ℂ) (perm : f=(g*h)*(i*t))
      (pos : ∀ j,0 ≤ (g*h) (p^j)) (pos' : ∀ j,0 ≤ (i*t) (p^j)) : 0 ≤ f (p^k) := by rw [perm]; exact pairz _ _ pos pos' k
  rcases cc with x|x|x <;> rcases dd with y|y|y
  all_goals simp only [x,y,zero_mul,mul_zero,one_mul,neg_one_mul,neg_neg,one_pow] at ap bp cp
  all_goals change 0 ≤ f (p^k)
  all_goals first
    | solve | exact comb _ _ _ _ (show f=((zeta:ArithmeticFunction ℂ)*a)*(b*c) by dsimp [f]; ac_rfl) (pairz _ _ (by simp [zp]) (by intro j; rw [ap]; positivity)) (pairz _ _ (by intro j; rw [bp]; positivity) (by intro j; rw [cp]; positivity))
    | solve | exact comb _ _ _ _ (show f=((zeta:ArithmeticFunction ℂ)*a)*(b*c) by dsimp [f]; ac_rfl) (pospair _ _ zp ap) (pairz _ _ (by intro j; rw [bp]; positivity) (by intro j; rw [cp]; positivity))
    | solve | exact comb _ _ _ _ (show f=((zeta:ArithmeticFunction ℂ)*b)*(a*c) by dsimp [f]; ac_rfl) (pospair _ _ zp bp) (pairz _ _ (by intro j; rw [ap]; positivity) (by intro j; rw [cp]; positivity))
    | solve | exact comb _ _ _ _ (show f=((zeta:ArithmeticFunction ℂ)*b)*(a*c) by dsimp [f]; ac_rfl) (pospair _ _ zp bp) (pospair _ _ ap cp)
    | solve | exact comb _ _ _ _ (show f=((zeta:ArithmeticFunction ℂ)*a)*(b*c) by dsimp [f]; ac_rfl) (pospair _ _ zp ap) (pospair _ _ bp cp)
    | solve | exact comb _ _ _ _ (show f=((zeta:ArithmeticFunction ℂ)*a)*(c*b) by dsimp [f]; ac_rfl) (pospair _ _ zp ap) (pospair _ _ cp bp)

end
end Erdos970.Research.SmallAP128
