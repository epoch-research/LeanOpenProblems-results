import Submission.R970.MarkedBoxes12

/-! Integration interfaces for physical lower-flow prefixes before macro steering,
and the original Erdős 970 micro-dyad configuration. -/
namespace Slab12
open MarkedBox12 Forced12 LowerFlow12 Flow6 Real Filter
open scoped Classical
noncomputable section

/-- Before macro steering. The data `y,t` are exactly the current physical
height and last prime-log cutoff. The final `continue` clause is stable under
appending an arbitrary (subthreshold or suprathreshold) physical word. -/
structure Macro (B : Config) (cut : ℝ) (d : ℕ) (y t : ℝ) : Prop where
  positive : 0 < d
  last_bound : ∀ p ∈ d.primeFactorsList, log (p:ℝ) ≤ t
  lo : B.L/100 ≤ y
  hi : y ≤ B.L/10
  regular : 3*t ≤ y
  route : ∃ (x : Reg actualC) (init w : List Forced12.Pair) (t₀ : ℝ),
    Pairs.product (init++w) = d ∧
    actualFlow.Occurs (steps B.s) (mark B.s B.η) B.lo B.hi x w ∧
    (∀p∈Pairs.primes init, p.Prime ∧ Flow6.ell p ≤ x.t) ∧
    y = B.Y₀ + PhysicalRosser.ell (Pairs.primes (init++w)) ∧
    cut ≤ exp t₀ ∧
    ∀ v : List Forced12.Pair, Physical y t v → Physical B.Y₀ t₀ (init++(w++v))

/-- Fixed observable scales. Quantifying over configurations with these fields
lets callers choose proof terms constructing the identical geometric config. -/
structure Dims (B : Config) (s H : ℕ) (Cg Q : ℝ) : Prop where
  size : B.s = s
  level : B.D = H
  axis : B.X = (H:ℝ)/(2*Q)
  mesh_eq : B.η = mesh Cg (log H)
  lower : B.lo = Flow.Ylo (log H)
  upper : B.hi = Flow.Yhi (log H)

end
end Slab12
