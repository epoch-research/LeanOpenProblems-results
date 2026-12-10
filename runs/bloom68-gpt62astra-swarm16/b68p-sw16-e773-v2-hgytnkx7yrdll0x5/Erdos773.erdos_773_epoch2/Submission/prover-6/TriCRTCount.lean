import Submission.TriCRTGrid

/-! Exact finite quotient-grid counting identity, first for compact integer words on
an arbitrary finite set. The only size condition ensures zero is not aliased. -/
namespace Erdos773.TriCRT.Row
open Finset
open scoped BigOperators
noncomputable section
variable (R : Row)

/-- The cleared-denominator identity linking the three signed frequencies. -/
lemma form_div (x y z : ℤ) : ((R.form x y z:ℤ):ℝ)/R.Q =
    (R.e₁:ℤ)*(x:ℝ)/R.s₁ + (R.e₂:ℤ)*(y:ℝ)/R.s₂ + (R.e₃:ℤ)*(z:ℝ)/R.s₃ := by
  simp only [form,w₁,w₂,w₃,s₁,s₂,s₃,Q,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp [R.ha,R.hb,R.hc]

/-- The three table normalizations leave a factor of Q, not 1 or Q². -/
def triTable (S : Finset ℤ) (N : ℕ) (f g h : ℤ → ℂ) (θ : ℝ) :=
  R.triangle (table S N R.s₁ R.e₁ f θ) (table S N R.s₂ R.e₂ g θ) (table S N R.s₃ R.e₃ h θ)

theorem triTable_eq (S : Finset ℤ) (N : ℕ) (f g h : ℤ → ℂ) (θ : ℝ) :
    R.triTable S N f g h θ = (R.Q:ℂ)/N^3 * ∑ x : Triple S,
      mon f g h x * turn (-θ*(R.qform x:ℝ)/R.Q) * (if (R.Q:ℤ) ∣ R.qform x then 1 else 0) := by
  unfold triTable table
  rw [triangle_scale, R.triangle_collect S
    (fun x : ℤ => f x * turn (-(R.e₁:ℤ)*θ*x/R.s₁))
    (fun x : ℤ => g x * turn (-(R.e₂:ℤ)*θ*x/R.s₂))
    (fun x : ℤ => h x * turn (-(R.e₃:ℤ)*θ*x/R.s₃))]
  have expo (x : Triple S) :
      (-(R.e₁:ℤ)*θ*(x.1:ℤ)/R.s₁ + -(R.e₂:ℤ)*θ*(x.2.1:ℤ)/R.s₂ + -(R.e₃:ℤ)*θ*(x.2.2:ℤ)/R.s₃ : ℝ) =
        -θ*(R.qform x:ℝ)/R.Q := by rw [mul_div_assoc (-θ), R.form_div]; ring
  have E (x : Triple S) : mon (fun x : ℤ => f x * turn (-(R.e₁:ℤ)*θ*x/R.s₁))
      (fun x : ℤ => g x * turn (-(R.e₂:ℤ)*θ*x/R.s₂))
      (fun x : ℤ => h x * turn (-(R.e₃:ℤ)*θ*x/R.s₃)) x =
      mon f g h x * turn (-θ*(R.qform x:ℝ)/R.Q) := by
    rw [← expo, turn_add, turn_add]; unfold mon; ring
  simp_rw [E]; rw [← mul_div_assoc, ← div_mul_eq_mul_div]
  congr 1; simp only [s₁,s₂,s₃,Q,Nat.cast_mul]
  by_cases hn : N=0
  · simp [hn]
  · field_simp [R.ha,R.hb,R.hc,hn]

/-- The full ordinary integer-plane sum on S, without any cyclic identification. -/
def planeSum (S : Finset ℤ) (f g h : ℤ → ℂ) :=
  ∑ x : Triple S, if R.qform x = 0 then mon f g h x else 0

/-- Formula (5), with arbitrary physical scale D and the precise factor D N / (Q B).
The no-wrap hypothesis is directly on the actual signed integer linear form. -/
theorem count_grid (S : Finset ℤ) (N B : ℕ) [NeZero N] [NeZero B] (D : ℝ)
    (hB : ∀ x : Triple S, (R.qform x).natAbs < R.Q*B) (f g h : ℤ → ℂ) :
    (D:ℂ)/N^2 * R.planeSum S f g h = ((D:ℂ)*N/(R.Q*B)) *
      ∑ t : ZMod B, R.triTable S N f g h (grid t) := by
  have det (x : Triple S) :
      (∑ t : ZMod B, mon f g h x * turn (-grid t*(R.qform x:ℝ)/R.Q) *
        (if (R.Q:ℤ) ∣ R.qform x then 1 else 0)) =
      (B:ℂ) * (if R.qform x=0 then mon f g h x else 0) := by
    by_cases hd : (R.Q:ℤ) ∣ R.qform x
    · simp only [hd, if_true, mul_one, ← mul_sum, detect (R.qform x) hd (hB x)]
      split_ifs <;> ring
    · have hz : R.qform x ≠ 0 := fun h => hd (h ▸ dvd_zero _)
      simp only [hd,hz,if_false,mul_zero,sum_const_zero]
  simp_rw [triTable_eq, ← mul_sum]
  rw [sum_comm (s := (univ : Finset (ZMod B))) (t := (univ : Finset (Triple S)))]
  simp_rw [det, ← mul_sum]
  unfold planeSum
  simp only [Q, Nat.cast_mul]
  field_simp [NeZero.ne B, NeZero.ne N, R.ha, R.hb, R.hc]

end
end Erdos773.TriCRT.Row
