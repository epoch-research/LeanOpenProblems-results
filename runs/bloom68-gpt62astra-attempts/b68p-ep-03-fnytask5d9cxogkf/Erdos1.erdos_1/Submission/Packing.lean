import Mathlib

/-! An augmented rational basis. The columns other than `p` span the sum-zero
section. Integer combinations of those columns avoid the open unit cube. -/
namespace DSS

open Matrix

structure Pack (ι : Type) [Fintype ι] [DecidableEq ι] where
  M : Matrix ι ι ℚ
  p : ι
  mass : ℚ
  mass_pos : 0 < mass
  det_ne : M.det ≠ 0
  charge : ∀ x : ι → ℚ, ∑ i, (M *ᵥ x) i = mass * x p
  guard : ∀ z : ι → ℤ, z p = 0 → (∀ i, |(M *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0

def Pack.cost {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pack ι) : ℚ :=
  |P.M.det| / P.mass

lemma Pack.cost_pos {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pack ι) : 0 < P.cost :=
  div_pos (abs_pos.mpr P.det_ne) P.mass_pos

end DSS
