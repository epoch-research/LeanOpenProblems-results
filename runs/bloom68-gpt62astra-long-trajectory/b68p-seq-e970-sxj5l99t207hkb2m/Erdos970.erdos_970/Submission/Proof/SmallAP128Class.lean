import Submission.Proof.SmallAP128Twist

/-! Log-harmonic Mertens in a single residue class. We keep the small `L(1,χ)`
cost visible. This is a theorem about ordinary primes, with no input about a cover. -/
namespace Erdos970.Research.SmallAP128
open Finset Real Filter
open scoped Classical Topology ArithmeticFunction
noncomputable section

def headCost (q : ℕ) [NeZero q] := Brun.Edge.primeLogBound + log q +
  (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q)), (powerCost+8*(conductorLog q)^2/‖χ.LFunction 1‖))

def primeLogClass (X : ℕ) {q : ℕ} (a : ZMod q) := ∑ p ∈ (Nat.primesLE X).filter (fun p : ℕ => (p:ZMod q)=a), log (p:ℝ) / (p:ℝ)

private theorem principal_cost (q X : ℕ) [NeZero q] :
    ‖primeTwist (1 : DirichletCharacter ℂ q) X - ((∑ p∈Nat.primesLE X,log p / (p:ℝ)):ℝ)‖ ≤ log q := by
  let S := Nat.primesLE X
  have fn (p : ℕ) (hp : p∈S) : ‖(log p/(p:ℝ)) • (1:DirichletCharacter ℂ q) p - ((log p/(p:ℝ):ℝ):ℂ)‖ ≤ (if p∣q then log p else 0) := by
    have pr := Nat.prime_of_mem_primesLE hp
    by_cases dv : p∣q
    · have no : ¬IsUnit (p:ZMod q) := fun h => (ZMod.isUnit_prime_iff_not_dvd pr).mp h dv
      simp only [MulChar.map_nonunit _ no, smul_zero,zero_sub,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0≤log p/(p:ℝ)),if_pos dv]
      exact div_le_self (log_natCast_nonneg _) (Nat.one_le_cast.mpr pr.one_le)
    · simp [MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd pr).mpr dv),Complex.real_smul,dv]
  have sub : S.filter (· ∣ q) ⊆ q.primeFactors := fun p hp => (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 (NeZero.ne q)
  have lp : ∑ p∈q.primeFactors,log (p:ℝ) ≤ log q := by
    rw [←log_prod (fun i hi => Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hi).ne'),←Nat.cast_prod]
    exact log_le_log (Nat.cast_pos.mpr (prod_pos fun _ hi => Nat.pos_of_mem_primeFactors hi)) (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)))
  simp only [primeTwist,Complex.ofReal_sum,←sum_sub_distrib]
  apply (norm_sum_le_of_le _ fn).trans; rw [←sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => log_natCast_nonneg i).trans lp

/-- Bounded absolute error at every cutoff, with φ(q) multiplying the error on the left. -/
theorem AP_log_estimate {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {X : ℕ} (hx : 1≤X) :
    |(q.totient:ℝ)*primeLogClass X a - log X| ≤ headCost q := by
  let W := fun p : ℕ => log p/(p:ℝ)
  have calcAP : (q.totient:ℂ)*(primeLogClass X a:ℂ) = ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * primeTwist χ X := by
    simp only [primeTwist,mul_sum,Complex.real_smul]; rw [sum_comm]
    simp only [primeLogClass,sum_filter,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have ort := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (p:ZMod q)
    have term (c : DirichletCharacter ℂ q) : c a⁻¹ * ((W p:ℂ)*c p) = (W p:ℂ)*(c a⁻¹*c p) := by ring
    change _=∑ χ : DirichletCharacter ℂ q, χ a⁻¹*((W p:ℂ)*χ p)
    simp_rw [term]; rw [←mul_sum,ort]; by_cases e : (p:ZMod q)=a
    · simp [e,W,mul_comm]
    · simp [e,Ne.symm e]
  let S := ∑ p∈Nat.primesLE X, W p
  let b := ({1}ᶜ : Finset (DirichletCharacter ℂ q))
  have aa : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a,(ZMod.inv_mul_of_unit a ha).symm⟩
  rw [Fintype.sum_eq_add_sum_compl 1,MulChar.one_apply aa,one_mul] at calcAP
  have main : |S-log X| ≤ Brun.Edge.primeLogBound := by simpa [S,W] using Brun.Edge.prime_log_prefix_estimate (t:=(X:ℝ)) (Nat.one_le_cast.mpr hx)
  have er := norm_sum_le_of_le b (f:=fun χ : DirichletCharacter ℂ q => χ a⁻¹ * primeTwist χ X) (n:=fun χ => powerCost+8*(conductorLog q)^2/‖χ.LFunction 1‖) fun χ h => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (primeTwist_bound χ (by simpa [b] using h) _)
  have eqn : (q.totient:ℂ)*(primeLogClass X a:ℂ) - (log X:ℝ) = (primeTwist (1:DirichletCharacter ℂ q) X - (S:ℂ)) + ((S-log X:ℝ):ℂ) + ∑ χ∈b,χ a⁻¹*primeTwist χ X := by rw [calcAP]; push_cast; ring
  have cost := norm_add_le ((primeTwist (1:DirichletCharacter ℂ q) X - (S:ℂ)) + ((S-log X:ℝ):ℂ)) (∑ χ∈b,χ a⁻¹*primeTwist χ X)
  rw [←eqn,←Complex.ofReal_natCast (q.totient),←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at cost
  have rest := norm_add_le (primeTwist (1:DirichletCharacter ℂ q) X - (S:ℂ)) ((S-log X:ℝ):ℂ)
  simp only [Complex.norm_real,Real.norm_eq_abs] at rest
  have pr : ‖primeTwist (1:DirichletCharacter ℂ q) X - (S:ℂ)‖ ≤ log q := principal_cost q X
  change _≤_+_+∑ χ∈b,_; linarith only [cost,rest,main,pr,er]

end
end Erdos970.Research.SmallAP128
