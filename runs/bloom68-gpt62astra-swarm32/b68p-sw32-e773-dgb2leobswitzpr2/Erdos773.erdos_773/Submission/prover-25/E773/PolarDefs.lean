import Submission.E773.Ensemble

/-! Common row-offset notation for single product-slot polarisation. -/

namespace E773.Polar7

/-- Subset sums of the given list of offsets. -/
def shifts : List ℤ → Finset ℤ
  | [] => {0}
  | a :: w => shifts w ∪ (shifts w).image (a + ·)

/-- Six ordered pairs used in two polarisations with one common first step. -/
def pairs (v s t m n : ℤ) : Fin 6 → ℤ × ℤ := ![(v,s),(v,t),(s,t),(v,m),(v,n),(m,n)]

/-- Second row difference around a fixed base row, at the column `j`. -/
def curv (Z : ℤ → ℤ → T) (d a b j : ℤ) : T :=
  Z (d+a+b) j - Z (d+a) j - Z (d+b) j + Z d j

end E773.Polar7
