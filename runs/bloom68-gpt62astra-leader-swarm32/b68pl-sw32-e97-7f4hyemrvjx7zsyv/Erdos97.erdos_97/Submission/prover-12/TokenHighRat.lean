import FormalConjecturesUtil

/-! Exact continuous quadratic remainder for the product of normalized high circle factors. -/

noncomputable section

open Complex Finset

namespace TokenHighRat

/-- Rotating `η n = 1 - 1/g` around the chosen circle, expressed relative to `g`. -/
def factor (η : ℝ) (n : ℂ) (d ε : ℝ) : ℂ :=
  (1 + (2*(η:ℂ)*n - 1)*I*↑(ε*d/(2*η))) / (1-I*↑(ε*d/(2*η)))

private theorem den_ne (z : ℝ) : 1 - I*(z:ℂ) ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simpa using h'

private def quad (η : ℝ) (n : ℂ) (d ε : ℝ) : ℂ :=
  -n * (d:ℂ)^2 / (2*(η:ℂ)) / (1-I*↑(ε*d/(2*η)))

private theorem single (η : ℝ) (n : ℂ) (d ε : ℝ) (hη : η ≠ 0) :
    factor η n d ε = 1 + (ε:ℂ)*(I*n*(d:ℂ)) + (ε:ℂ)^2 * quad η n d ε := by
  have hη' : (η:ℂ) ≠ 0 := by exact_mod_cast hη
  have hd := den_ne (ε*d/(2*η))
  unfold factor quad
  rw [div_eq_iff hd, add_mul, mul_assoc ((ε:ℂ)^2), div_mul_cancel₀ _ hd]
  push_cast
  field_simp
  ring_nf
  simp

private theorem quad_cont (η : ℝ) (n : ℂ) (d : ℝ) :
    Continuous (quad η n d) := by
  unfold quad
  apply Continuous.div
  · exact continuous_const
  · fun_prop
  · intro ε; exact den_ne _

@[simp] private theorem quad_zero (η : ℝ) (n : ℂ) (d : ℝ) :
    quad η n d 0 = -n * (d:ℂ)^2 / (2*(η:ℂ)) := by simp [quad]

/-- A product of quadratic remainders, without differentiating the remainder functions. -/
private theorem prod_quad {ι : Type*} (f : ι → ℝ → ℂ) (b : ι → ℂ) (c : ι → ℝ → ℂ)
    (hc : ∀ i, Continuous (c i))
    (hf : ∀ i (ε : ℝ), f i ε = 1 + (ε:ℂ)*b i + (ε:ℂ)^2*c i ε) (U : Finset ι) :
    ∃ C : ℝ → ℂ, Continuous C ∧
      (∀ ε : ℝ, ∏ i ∈ U, f i ε = 1 + (ε:ℂ)*(∑ i ∈ U, b i) + (ε:ℂ)^2*C ε) ∧
      C 0 = (∑ i ∈ U, c i 0) + ((∑ i ∈ U, b i)^2 - ∑ i ∈ U, (b i)^2)/2 := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, continuous_const, by simp, by simp⟩
  | insert i U hi ih =>
    rcases ih with ⟨J, hJ, h1, h0⟩
    let s := ∑ j ∈ U, b j
    refine ⟨fun ε => c i ε + J ε + b i * s
      + (ε:ℂ)*(b i * J ε + c i ε * s) + (ε:ℂ)^2 * c i ε * J ε, ?_, ?_, ?_⟩
    · have := hc i
      fun_prop
    · intro ε
      rw [Finset.prod_insert hi, Finset.sum_insert hi, hf, h1]
      dsimp [s]
      ring
    · simp [s, hi, h0]
      ring

/-- For high slots with a common `η`, the exact second coefficient of their product.
This holds for every real value of `ε`, not just eventually. -/
theorem expand {ι : Type*} (U : Finset ι) (η : ℝ) (n : ℂ) (d : ι → ℝ) (hη : η ≠ 0) :
    ∃ B₂ : ℝ → ℂ, Continuous B₂ ∧
      (∀ ε : ℝ, ∏ i ∈ U, factor η n (d i) ε =
        1 + (ε:ℂ)*(I*n)*(↑(∑ i ∈ U, d i):ℂ) + (ε:ℂ)^2*B₂ ε) ∧
      B₂ 0 = -n / (2*(η:ℂ)) * (↑(∑ i ∈ U, (d i)^2):ℂ)
        - n^2/2 * (↑((∑ i ∈ U, d i)^2 - ∑ i ∈ U, (d i)^2):ℂ) := by
  rcases prod_quad (fun i => factor η n (d i)) (fun i => I*n*(d i:ℂ))
    (fun i => quad η n (d i)) (fun i => quad_cont η n (d i))
    (fun i ε => single η n (d i) ε hη) U with ⟨B,hB,h1,h0⟩
  refine ⟨B,hB, ?_, ?_⟩
  · intro ε
    rw [h1, ← Finset.mul_sum]
    push_cast
    ring
  · have hq (x : ℝ) : quad η n x 0 = -n/(2*(η:ℂ))*(x:ℂ)^2 := by rw [quad_zero]; ring
    simp_rw [hq] at h0
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h0
    simp_rw [mul_pow (I*n) _ 2, mul_pow I, I_sq, neg_one_mul] at h0
    rw [← Finset.mul_sum] at h0
    rw [h0]
    push_cast
    ring

end TokenHighRat
