import FormalConjecturesUtil

/-! Elementary normalization for the two linear sieve delay profiles. -/
set_option autoImplicit false
noncomputable section
namespace Profile4
open Real Set Filter MeasureTheory
open scoped Topology

/-- `false` for the lower norm, `true` for the upper. -/
def cut : Bool → ℝ := fun b ↦ if b then 3 else 2
/-- Lower state has natural `s≥2`, upper state `s≥1`. -/
def lo : Bool → ℝ := fun b ↦ if b then 1 else 2
@[simp] lemma cut_false : cut false = 2 := rfl
@[simp] lemma cut_true : cut true = 3 := rfl
@[simp] lemma lo_false : lo false = 2 := rfl
@[simp] lemma lo_true : lo true = 1 := rfl

/-- The simple unnormalized delay profiles with `s F = 2` initially.
Outside `s≥1` a continuous arbitrary extension is used. Scaling both components
by their common limiting value will give the normalized functions. -/
structure Raw where
  g : Bool → ℝ → ℝ
  cont : ∀ b, Continuous (g b)
  left : ∀ b (x : ℝ), 1 ≤ x → x ≤ cut b → x * g b x = if b then 2 else 0
  /-- This integral identity includes `x = cut b` and gives smoothness on open subintervals. -/
  eq_int : ∀ b (x : ℝ), cut b ≤ x → x * g b x = (if b then 2 else 0) +
    ∫ t in (cut b - 1)..(x - 1), g (!b) t

/-- The unnormalized signed derivatives, clamped at the cut. Explicit even below the cut. -/
def Raw.H (R : Raw) (b : Bool) (x : ℝ) : ℝ :=
  let y := max x (cut b)
  (if b then -1 else 1) * y * (R.g (!b) (y - 1) - R.g b y)

/-- Uniform rapid decay of both profiles' errors at their same positive limit.
Estimates for `H` follow immediately from its definition; the unbounded factors `x`
are absorbed by raising `A`. -/
structure LimitData (R : Raw) where
  c : ℝ
  cpos : 0 < c
  decay : ∀ (A : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ b (x : ℝ), 1 ≤ x →
    |R.g b x - c| ≤ C * Real.exp (-A * x)

end Profile4
