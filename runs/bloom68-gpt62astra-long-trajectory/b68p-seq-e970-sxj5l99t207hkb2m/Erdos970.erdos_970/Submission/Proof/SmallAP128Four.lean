import Submission.Proof.SmallAP128RealAxis

/-! Real four-character product. Even at imprimitive primes the common modulus
makes the Euler factor exactly 1, not an uncontrolled missing Euler product. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter
open scoped Topology
noncomputable section

private theorem local_four {a : ℝ} (aa : 0≤a) (al : a<1) (ε δ : ℂ)
    (he : ε=1 ∨ ε= -1) (hd : δ=1 ∨ δ= -1) :
    1 ≤ ‖(1-(a:ℂ))⁻¹ * (1-ε*a)⁻¹ * (1-δ*a)⁻¹ * (1-(ε*δ)*a)⁻¹‖ := by
  have w : 0<1-a := sub_pos.mpr al
  have u : 1-a≤1 := sub_le_self _ aa
  have wp : 0<1+a := by linarith
  have prod : (1-a)*(1+a) ≤ 1 := by nlinarith only [sq_nonneg a]
  have iw : 1≤(1-a)⁻¹ := (one_le_inv₀ w).mpr u
  have ip : 1≤(1-a)⁻¹*(1+a)⁻¹ := by rw [←mul_inv]; exact (one_le_inv₀ (mul_pos w wp)).mpr prod
  have e1 : ‖(1:ℂ)-(a:ℂ)‖ = 1-a := by rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg w.le]
  have e2 : ‖(1:ℂ)+(a:ℂ)‖ = 1+a := by rw [←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg wp.le]
  rcases he with rfl|rfl <;> rcases hd with rfl|rfl
  all_goals simp only [one_mul,neg_one_mul,neg_neg,sub_neg_eq_add,norm_mul,norm_inv,e1,e2]
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le iw iw) iw) iw
  all_goals
    apply (one_le_mul_of_one_le_of_one_le ip ip).trans_eq
    ring

/-- Effective real-axis positivity for a biquadratic character product. -/
theorem quadratic_product {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)
    (hc : χ^2=1) (hd : ψ^2=1) {s : ℝ} (hs : 1<s) :
    1 ≤ ‖(1:DirichletCharacter ℂ q).LFunction s * χ.LFunction s * ψ.LFunction s * (χ*ψ).LFunction s‖ := by
  let E (c : DirichletCharacter ℂ q) (p : ℕ) := (1-c p*(p:ℂ)^(-(s:ℂ)))⁻¹
  have point (p : ℕ) (pr : p.Prime) : 1≤ ‖E 1 p * E χ p * E ψ p * E (χ*ψ) p‖ := by
    by_cases un : IsUnit (p:ZMod q)
    · have atp (c : DirichletCharacter ℂ q) (h : c^2=1) : c p=1 ∨ c p= -1 := sq_eq_one_iff.mp (by rw [←c.pow_apply' two_ne_zero,h,MulChar.one_apply un])
      let a := (p:ℝ)^(-s)
      have aa : 0≤a := rpow_nonneg (Nat.cast_nonneg _) _
      have al : a<1 := rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr pr.one_lt) (by linarith)
      have cp : (a:ℂ)=(p:ℂ)^(-(s:ℂ)) := by simp [a,Complex.ofReal_cpow]
      simpa only [E,MulChar.one_apply un,one_mul,MulChar.mul_apply,cp] using local_four aa al (χ p) (ψ p) (atp χ hc) (atp ψ hd)
    · simp [E,MulChar.map_nonunit _ un]
  have euler (c : DirichletCharacter ℂ q) : Tendsto (fun n => ∏ p∈Nat.primesBelow n,E c p) atTop (𝓝 (c.LFunction s)) := by
    rw [c.LFunction_eq_LSeries hs]; exact c.LSeries_eulerProduct hs
  apply ge_of_tendsto (((((euler 1).mul (euler χ)).mul (euler ψ)).mul (euler (χ*ψ))).norm)
  filter_upwards [] with n
  change 1≤‖_ * _ * _ * _‖
  rw [←prod_mul_distrib,←prod_mul_distrib,←prod_mul_distrib,norm_prod]
  exact one_le_prod (fun p hp => point p (Nat.prime_of_mem_primesBelow hp))

end
end Erdos970.Research.SmallAP128
