import FormalConjecturesUtil

/-! Finite harmonic analysis for the shifted-prime estimates. -/
noncomputable section
namespace E821
open Finset Real
open scoped ComplexConjugate

/-- The exponential of period one. -/
def e (x : ℝ) : ℂ := (Real.fourierChar x : ℂ)
@[simp] lemma e_zero : e 0 = 1 := by simp [e]
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by simp [e, AddChar.map_add_eq_mul]
@[simp] lemma e_neg (x : ℝ) : e (-x) = conj (e x) := by
  norm_num [e, Real.fourierChar_apply, ← Complex.exp_conj, map_ofNat]
lemma e_sub (x y : ℝ) : e (x - y) = e x * conj (e y) := by rw [sub_eq_add_neg, e_add, e_neg]
@[simp] lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by simp [e, Real.fourierChar_apply, Complex.norm_exp]
@[simp] lemma e_int (x : ℤ) : e x = 1 := by
  rw [e, Real.fourierChar_apply]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I x using 2
  ring
@[simp] lemma e_nat (x : ℕ) : e x = 1 := by exact_mod_cast e_int x
lemma e_nat_mul (x : ℝ) (m : ℕ) : e (m * x) = e x ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, e_add, ih, pow_succ]

variable {ι : Type*}
lemma ccs (s : Finset ι) (f g : ι → ℂ) :
    ‖∑ i ∈ s, f i * g i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖ ^ 2) * ∑ i ∈ s, ‖g i‖ ^ 2 := by
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun i => ‖g i‖))
  gcongr
  simpa only [norm_mul] using norm_sum_le s (fun i => f i * g i)

lemma cs_card (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  simpa using ccs s (fun _ => 1) f

lemma rs_card (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f

end E821
