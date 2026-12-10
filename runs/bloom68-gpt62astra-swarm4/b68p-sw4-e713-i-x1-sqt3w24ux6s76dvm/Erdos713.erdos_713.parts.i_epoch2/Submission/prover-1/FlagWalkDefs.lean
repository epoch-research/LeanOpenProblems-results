import Submission.FlagGraphDefs713

/-! # Weighted walks on ordinary flags for the guarded-flag construction -/

namespace FlagWalk
open Finset SimpleGraph

structure Complex {V : Type*} (G : SimpleGraph V) where
  flags : Finset (V × V)
  inc : ∀ x ∈ flags, G.Adj x.1 x.2
  K : (x y : ↥flags) → ℝ
  pi : (x : ↥flags) → ℝ
  K_nonneg : ∀ x y, 0 ≤ K x y
  pi_nonneg : ∀ x, 0 ≤ pi x
  row_sum : ∀ x, ∑ y, K x y = 1
  pi_sum : ∑ x, pi x = 1
  balance : ∀ x y, pi x * K x y = pi y * K y x
  cross : ∀ x y, 0 < K x y → (x.val.1, y.val.2) ∈ flags ∧ (y.val.1, x.val.2) ∈ flags

namespace Complex
variable {V : Type*} {G : SimpleGraph V} (C : Complex G)
abbrev F := ↥C.flags

open scoped Classical in
def diffuse (p : ℝ) : Prop := ∀ (x : C.F) (z : V),
  ∑ y ∈ Finset.univ.filter (fun y : C.F => y.val.1 = z ∨ y.val.2 = z), C.K x y ≤ p
  -- relation uses classical equality

end Complex
end FlagWalk
