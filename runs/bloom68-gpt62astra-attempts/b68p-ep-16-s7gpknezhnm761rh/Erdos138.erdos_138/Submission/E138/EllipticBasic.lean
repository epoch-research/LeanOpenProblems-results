import Submission.E138.FineCommon

/-! The sine potentials. The symmetric coefficient in `G` counts each off-diagonal
product twice, but counts each square only once, with coefficient `d i / 2`. -/
namespace E138.Elliptic
noncomputable section
open scoped BigOperators ContDiff

variable {m : ℕ}

def ratio (m : ℕ) : ℝ := 1 / (100 * ((m : ℝ) + 1)^2)
def b (i : Fin m) : ℝ := (ratio m)^i.val
def a (i : Fin m) : ℝ := (b i)^3
def d (i : Fin m) : ℝ := (b i)^4
def floorWeight (m : ℕ) : ℝ := ((ratio m)^m)^4

theorem ratio_pos (m : ℕ) : 0 < ratio m := by unfold ratio; positivity
theorem ratio_le_one (m : ℕ) : ratio m ≤ 1 := by
  unfold ratio
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]
theorem b_pos (i : Fin m) : 0 < b i := pow_pos (ratio_pos m) _
theorem b_le_one (i : Fin m) : b i ≤ 1 := pow_le_one₀ (ratio_pos m).le (ratio_le_one m)
theorem a_pos (i : Fin m) : 0 < a i := pow_pos (b_pos i) _
theorem a_le_one (i : Fin m) : a i ≤ 1 := pow_le_one₀ (b_pos i).le (b_le_one i)
theorem d_pos (i : Fin m) : 0 < d i := pow_pos (b_pos i) _
theorem floorWeight_pos (m : ℕ) : 0 < floorWeight m := pow_pos (pow_pos (ratio_pos m) _) _

def coeff (i j : Fin m) : ℝ :=
  if i = j then d i / 2 else if i < j then b i * a j else b j * a i

def freq : ℝ := 2 * Real.pi
theorem freq_pos : 0 < freq := mul_pos (by norm_num) Real.pi_pos

def S (x : Vect m) : Vect m := fun i => Real.sin (freq * x i)
def C (x : Vect m) : Vect m := fun i => Real.cos (freq * x i)

def F (x : Vect m) : ℝ := ∑ i, a i * S x i
def H (x : Vect m) : ℝ := 2 * ∑ i, b i * S x i
def G (x : Vect m) : ℝ := ∑ i, ∑ j, coeff i j * (S x i * S x j)

theorem smoothF : ContDiff ℝ ∞ (F (m := m)) := by unfold F S; fun_prop
theorem smoothG : ContDiff ℝ ∞ (G (m := m)) := by unfold G S; fun_prop

theorem S_period (x : Vect m) (z : Fin m → ℤ) : S (fun i => x i + (z i : ℝ)) = S x := by
  funext i
  unfold S
  rw [mul_add, mul_comm freq (z i : ℝ)]
  exact Real.sin_add_int_mul_two_pi _ _

theorem perF : TorPeriodic (F (m := m)) := by intro x z; simp only [F, S_period]
theorem perG : TorPeriodic (G (m := m)) := by intro x z; simp only [G, S_period]

/-- Weighted directional energy; the entries of `w` include the angular frequency. -/
def energy (w : Vect m) : ℝ := ∑ i, d i * (w i)^2

/-- Second derivative of the `ij` summand of `G`. -/
def raw (s c w : Vect m) (i j : Fin m) : ℝ :=
  coeff i j * (2 * (c i * w i) * (c j * w j) - s i * s j * (w i^2 + w j^2))

/-- Minus the second derivative of `F`. -/
def lin (s w : Vect m) : ℝ := ∑ i, a i * (s i * w i^2)

/-- Second derivative with scalar coefficient `h` held fixed. -/
def curve (s c w : Vect m) (h : ℝ) : ℝ := (∑ i, ∑ j, raw s c w i j) + h * lin s w

end
end E138.Elliptic
