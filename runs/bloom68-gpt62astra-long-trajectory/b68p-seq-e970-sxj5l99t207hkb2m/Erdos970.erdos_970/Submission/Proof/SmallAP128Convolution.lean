import Mathlib

/-! Twisting the elementary identity `Λ * ζ = log` by `χ(n)/n`.
The resulting convolution will be used at the conditionally convergent endpoint,
but every sum in this module is finite. -/
namespace Erdos970.Research.SmallAP128
open Real Finset
open scoped ArithmeticFunction
noncomputable section

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def charCoeff (n : ℕ) : ℂ := χ n / (n:ℂ)

theorem charCoeff_mul (i j : ℕ) : charCoeff χ (i*j) = charCoeff χ i * charCoeff χ j := by
  simp [charCoeff,div_mul_div_comm]

def twisted (n : ℕ) : ℂ := charCoeff χ n * (Λ n:ℂ)

def MangoldtSum (n : ℕ) : ℂ := ∑ d∈Ioc 0 n, twisted χ d

theorem twist_norm (n : ℕ) : ‖twisted χ n‖ ≤ Λ n/n := by
  rw [twisted,charCoeff,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc ‖χ n‖ / n * Λ n ≤ 1 / n * Λ n := by gcongr; exact χ.norm_le_one _
       _ = _ := by ring

/-- No information on primes in classes is involved in this identity. -/
theorem log_convolution (n : ℕ) :
    ∑ k∈Ioc 0 n, charCoeff χ k * (Real.log k:ℂ) =
      ∑ d∈Ioc 0 n, twisted χ d * ∑ k∈Ioc 0 (n/d), charCoeff χ k := by
  let f : ArithmeticFunction ℂ := ⟨twisted χ,by simp [twisted,charCoeff]⟩
  let g : ArithmeticFunction ℂ := ⟨charCoeff χ,by simp [charCoeff]⟩
  have h (k : ℕ) : (f*g) k=charCoeff χ k * (Real.log k:ℂ) := by
    rw [ArithmeticFunction.mul_apply,← ArithmeticFunction.vonMangoldt_sum (n:=k),Complex.ofReal_sum,mul_sum]
    rw [Nat.sum_divisorsAntidiagonal (fun i j => f i*g j)]
    refine sum_congr rfl fun d hd => ?_
    have kd := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have dbl := charCoeff_mul χ d (k/d); rw [kd] at dbl
    change (charCoeff χ d * (Λ d:ℂ)) * charCoeff χ (k/d)=_
    rw [dbl]; ring
  convert ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f g n using 1
  · exact sum_congr rfl fun k _ => (h k).symm
  · rfl

end
end Erdos970.Research.SmallAP128
