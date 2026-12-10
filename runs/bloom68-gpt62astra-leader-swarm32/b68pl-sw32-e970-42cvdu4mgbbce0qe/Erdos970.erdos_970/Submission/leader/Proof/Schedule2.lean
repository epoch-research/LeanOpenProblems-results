import Submission.Proof.Restrict30

/-! Fiscal parameters of the actual interval hyperbola decomposition. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Shelf2
open Filter Finset Real

/-- Geometry of the divisor hyperbola in the cell `x < n ≤ y`. Log price is measured
in units `v = (log x)^(1/100)`. The ranges and floor operations are actual naturals. -/
structure Pack (x y q N : ℕ) (v : ℝ) where
  D : ℕ
  T : ℕ
  B : ℕ → ℕ
  dpos : 0 < D
  tpos : 0 < T
  logD : 1 + log D ≤ v^4
  logT : 1 + log T ≤ v^6
  sqrtTail : (2*(y:ℝ)/sqrt D)*(1+log y) ≤ ((y:ℝ)-x)/((q:ℝ)*v^30)
  logB : ∀ d ∈ Ioc 0 D, 1+log (B d) ≤ 2*v^100
  cover : ∀ d ∈ Ioc 0 D, y/d < (B d+1)*(T+1)
  first : ∀ d ∈ Ioc 0 D, ∀ b ∈ Ioc 0 (B d), N ≤ (x/d)/b ∧ v^4 ≤ log ((x/d)/b:ℕ)
  second : ∀ d ∈ Ioc 0 D, ∀ t ∈ Ioc 0 T,
    (x:ℝ)^(0.85:ℝ) ≤ (((y/d)/t:ℕ):ℝ) - (((x/d)/t:ℕ):ℝ) ∧
    (((y/d)/t:ℕ):ℝ) - (((x/d)/t:ℕ):ℝ) ≤ 2*((y:ℝ)-x)/((d:ℝ)*t)

end Erdos970.Shelf2
