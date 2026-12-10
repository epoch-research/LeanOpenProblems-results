import Submission.Proof.SmallAP128Weights
import Submission.Proof.SmallAP128Split

/-! A two-sided uniform bound for a twisted log-harmonic prime sum.
The only possible large factor in the bound is `1/‖L(1,χ)‖`. -/
namespace Erdos970.Research.SmallAP128
open Real Finset
open scoped ArithmeticFunction
noncomputable section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Conductor-explicit, including truncations below the period. -/
theorem mangoldt_product_bound (hχ : χ≠1) (X : ℕ) :
    ‖χ.LFunction 1‖ * ‖MangoldtSum χ X‖ ≤ 8*(conductorLog q)^2 := by
  rcases Nat.eq_zero_or_pos X with rfl|xp
  · simp [MangoldtSum]; positivity
  let Y := X/q
  let S := fun m => ∑ k∈Ioc 0 m, charCoeff χ k
  let D := fun d => twisted χ d * (χ.LFunction 1 - S (X/d))
  let T := ∑ d∈Ioc 0 X, charCoeff χ d * (log d:ℂ)
  have ID : ∑ d∈Ioc 0 X, D d = χ.LFunction 1 * MangoldtSum χ X - T := by
    simp only [D,S,T,MangoldtSum,mul_sub, sum_sub_distrib,←sum_mul,log_convolution,mul_comm (χ.LFunction 1)]
  have e := L_one_error χ hχ; simp_rw [block_harmonic] at e
  have t1 (d : ℕ) : ‖D d‖ ≤ (Λ d/d)*(2*q/(X/d+1:ℕ)) := by
    dsimp only [D]; rw [norm_mul]; exact mul_le_mul (twist_norm χ _) (e _) (norm_nonneg _) (by positivity)
  have cut : Y≤X := Nat.div_le_self ..
  have left := (norm_sum_le_of_le (Ioc 0 Y) (fun i _ => t1 i)).trans (mangoldt_small xp (NeZero.pos q))
  have t2 (d : ℕ) (hd : d∈Ioc Y X) : ‖D d‖ ≤ (Λ d/d)*(4+2*log q) := by
    have dp := (mem_Ioc.mp hd).1
    have prod : X<q*d := (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mp dp |>.trans_eq (mul_comm ..)
    have dd := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt dp)).mpr prod
    have lg : log (X/d:ℕ)≤log q := by
      rcases Nat.eq_zero_or_pos (X/d) with ze|pos
      · simp [ze,log_natCast_nonneg q]
      · exact log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr dd.le)
    have bound := (norm_sub_le (χ.LFunction 1) (S (X/d))).trans (add_le_add (L_norm_bound χ hχ) (harmonic_raw_bound χ _))
    dsimp only [D]; rw [norm_mul]
    exact mul_le_mul (twist_norm χ _) (bound.trans (by linarith only [lg])) (norm_nonneg _) (by positivity)
  have right := (norm_sum_le_of_le (Ioc Y X) t2); rw [←sum_mul] at right
  replace right := right.trans (mul_le_mul_of_nonneg_right (mangoldt_large (X:=X) (NeZero.pos q)) (by positivity : 0 ≤ 4+2*log q))
  have split := sum_Ioc_consecutive D (Nat.zero_le Y) cut
  have useful := norm_le_norm_sub_add (χ.LFunction 1 * MangoldtSum χ X) T
  rw [←ID,←split,norm_mul] at useful
  have lhs := norm_add_le (∑ d∈Ioc 0 Y,D d) (∑ d∈Ioc Y X,D d)
  have rt : ‖T‖≤(conductorLog q)^2 := log_twist_bound χ hχ X
  dsimp only [conductorLog] at rt ⊢; nlinarith only [useful,lhs,left,right,rt,log_natCast_nonneg q,sq_nonneg (log q)]

def powerRemainder (n : ℕ) := (if n.Prime then 0 else Λ n)/(n:ℝ)
def powerCost := ∑' n, powerRemainder n

theorem summable_powerRemainder : Summable powerRemainder := by
  apply (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0:ZMod 1)).congr
  intro n; simp [powerRemainder,ArithmeticFunction.vonMangoldt.residueClass,Subsingleton.elim (n:ZMod 1) 0]

theorem powerRemainder_nonneg (n : ℕ) : 0≤powerRemainder n := by unfold powerRemainder; positivity

theorem powerCost_nonneg : 0≤powerCost := tsum_nonneg powerRemainder_nonneg

def primeTwist (X : ℕ) := ∑ p∈Nat.primesLE X, (log p/(p:ℝ)) • χ p

omit [NeZero q] in
/-- Higher powers are removed in norm, with one summable majorant independent of χ and q. -/
theorem primeTwist_approx (X : ℕ) : ‖MangoldtSum χ X-primeTwist χ X‖ ≤ powerCost := by
  let P := (Ioc 0 X).filter Nat.Prime
  have pp : P=Nat.primesLE X := by ext p; simp only [P,mem_filter,mem_Ioc,Nat.mem_primesLE]; exact ⟨fun ⟨⟨_,u⟩,pr⟩ => ⟨u,pr⟩,fun ⟨u,pr⟩ => ⟨⟨pr.pos,u⟩,pr⟩⟩
  have ev : primeTwist χ X=∑ d∈P,twisted χ d := by
    unfold primeTwist; rw [←pp]; apply sum_congr rfl; intro d hd
    simp only [twisted,charCoeff,ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hd).2,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast]; ring
  rw [ev]; unfold MangoldtSum; change ‖_ - ∑ d∈(Ioc 0 X).filter Nat.Prime,_‖ ≤ _
  rw [sum_filter,←sum_sub_distrib]; refine (norm_sum_le_of_le _ (f:=fun d => twisted χ d - (if d.Prime then twisted χ d else 0)) (n:=powerRemainder) ?_).trans (summable_powerRemainder.sum_le_tsum _ (fun i _ => powerRemainder_nonneg i))
  intro d _; by_cases h : d.Prime <;> simp [h,powerRemainder,twist_norm]

/-- An effective-in-`L(1,χ)` Mertens bound, valid for *all* endpoints. -/
theorem primeTwist_bound (hχ : χ≠1) (X : ℕ) :
    ‖primeTwist χ X‖ ≤ powerCost+8*(conductorLog q)^2/‖χ.LFunction 1‖ := by
  have lp := norm_pos_iff.mpr (χ.LFunction_apply_one_ne_zero hχ)
  have bd := (le_div_iff₀ lp).mpr ((mul_comm ..).le.trans (mangoldt_product_bound χ hχ X))
  linarith only [norm_le_norm_sub_add (primeTwist χ X) (MangoldtSum χ X),norm_sub_rev (primeTwist χ X) (MangoldtSum χ X),primeTwist_approx χ X,bd]

end
end Erdos970.Research.SmallAP128
