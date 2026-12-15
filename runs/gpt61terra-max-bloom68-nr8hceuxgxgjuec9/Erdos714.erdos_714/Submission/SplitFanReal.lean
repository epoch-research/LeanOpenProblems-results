import Submission.SplitFanPolynomial

/-!
# Split fans: the explicit real-power upper bound

Extracting two cube roots from the finite polynomial estimate gives the exact
constant stated in the note.  This is an upper bound for the additional
`F₃`-free class; it does not settle Erdős 714 for all `K₄,₄`-free graphs.
-/

namespace Erdos714SplitFan

/-- Root extraction from the natural-number polynomial bound, including
`n=0` and the cases where either clipped subtraction is zero. -/
theorem polynomial_to_real (n e : ℕ)
    (hpoly : (((e - 2*n)^3 - 2*n^5)^3) ≤ 66*n^15) :
    (e : ℝ) ≤ (2 + (66 : ℝ)^(1/3 : ℝ))^(1/3 : ℝ) * (n : ℝ)^(5/3 : ℝ) + 2*(n : ℝ) := by
  let a : ℕ := e - 2*n
  let b : ℕ := a^3 - 2*n^5
  let q : ℝ := (66 : ℝ)^(1/3 : ℝ)
  let c : ℝ := (2+q)^(1/3 : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcbase : 0 ≤ 2+q := by linarith
  have hc : 0 ≤ c := by dsimp [c]; exact Real.rpow_nonneg hcbase _
  have hq3 : q^3 = 66 := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 66)]
    norm_num [Real.rpow_one]
  have hc3 : c^3 = 2+q := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcbase]
    norm_num [Real.rpow_one]
  have hn3 : ((n : ℝ)^(5/3 : ℝ))^3 = (n : ℝ)^5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num [Real.rpow_natCast]
  have hbpoly : b^3 ≤ 66*n^15 := by
    dsimp [b, a]
    exact hpoly
  have hbcast : (b : ℝ)^3 ≤ 66*(n : ℝ)^15 := by exact_mod_cast hbpoly
  have hbroot : (b : ℝ) ≤ q*(n : ℝ)^5 := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg b)
      (mul_nonneg hq (pow_nonneg (Nat.cast_nonneg n) _)) (by norm_num : (3 : ℕ) ≠ 0)).mp
    rw [mul_pow, hq3, ← pow_mul]
    exact hbcast
  have ha_nat : a^3 ≤ b + 2*n^5 := by dsimp [b]; omega
  have ha_cast : (a : ℝ)^3 ≤ (b : ℝ) + 2*(n : ℝ)^5 := by exact_mod_cast ha_nat
  have hacube : (a : ℝ)^3 ≤ (2+q)*(n : ℝ)^5 := by
    calc
      _ ≤ (b : ℝ) + 2*(n : ℝ)^5 := ha_cast
      _ ≤ q*(n : ℝ)^5 + 2*(n : ℝ)^5 := add_le_add hbroot le_rfl
      _ = (2+q)*(n : ℝ)^5 := by ring
  have haroot : (a : ℝ) ≤ c*(n : ℝ)^(5/3 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg a)
      (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (by norm_num : (3 : ℕ) ≠ 0)).mp
    rw [mul_pow, hc3, hn3]
    exact hacube
  have he_nat : e ≤ a + 2*n := by dsimp [a]; omega
  have he_cast : (e : ℝ) ≤ (a : ℝ) + 2*(n : ℝ) := by exact_mod_cast he_nat
  dsimp [c, q] at haroot
  linarith

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The split-fan extremal upper bound with the precise explicit constant
from the note, for shores of size at most `n`. -/
theorem edge_real_bound (n : ℕ) (E : A → B → Prop)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n)
    (hK : NoBiclique 4 E) (hF : ¬ HasInducedF3 E) :
    (edgeCount E : ℝ) ≤
      (2 + (66 : ℝ)^(1/3 : ℝ))^(1/3 : ℝ) * (n : ℝ)^(5/3 : ℝ) + 2*(n : ℝ) :=
  polynomial_to_real n (edgeCount E) (edge_polynomial n E hA hB hK hF)

/-- The exact same upper bound holds without any biclique assumption when
non-induced `F₃` is forbidden. -/
theorem edge_real_bound_of_no_fan (n : ℕ) (E : A → B → Prop)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n)
    (hF : ¬ HasFan 3 E) :
    (edgeCount E : ℝ) ≤
      (2 + (66 : ℝ)^(1/3 : ℝ))^(1/3 : ℝ) * (n : ℝ)^(5/3 : ℝ) + 2*(n : ℝ) :=
  polynomial_to_real n (edgeCount E) (edge_polynomial_of_no_fan n E hA hB hF)

#print axioms polynomial_to_real
#print axioms edge_real_bound
#print axioms edge_real_bound_of_no_fan

end Erdos714SplitFan
