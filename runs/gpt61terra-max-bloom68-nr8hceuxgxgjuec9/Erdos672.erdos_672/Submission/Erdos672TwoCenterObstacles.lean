import Mathlib

/-!
# Why an adjacent-center grouping need not yield an impossible square curve

These elementary identities exhibit four adjacent-center groups, but the
induced 0,31,37,72 square configuration has a positive nonconstant rational
point. This is not a counterexample to Erdős 672: it only refutes the idea
that an arbitrary grouped four-square pattern is automatically impossible.
-/
set_option maxHeartbeats 0
open scoped BigOperators
namespace Erdos672TwoCenterObstacles

def idx : Fin 4 → Fin 3 → ℕ :=
  ![![51,210,352], ![55,144,476], ![56,136,495], ![66,96,595]]

def groupP (n d : ℕ) (g : Fin 4) : ℕ := ∏ j : Fin 3, (n+idx g j*d)

theorem index_product (g : Fin 4) : (∏ j : Fin 3, idx g j) = 3769920 := by
  fin_cases g <;> norm_num [idx, Fin.prod_univ_succ]

theorem distance_product (g : Fin 4) :
    (∏ j : Fin 3, Nat.dist (idx g j) 1) = 3667950 := by
  fin_cases g <;> norm_num [idx, Fin.prod_univ_succ, Nat.dist]

theorem groupP_identities (n d : ℕ) :
    groupP n d 1 = groupP n d 0 + 31*(2*n*d*(n+d)) ∧
    groupP n d 2 = groupP n d 0 + 37*(2*n*d*(n+d)) ∧
    groupP n d 3 = groupP n d 0 + 72*(2*n*d*(n+d)) := by
  simp [groupP, Fin.prod_univ_succ, idx]
  constructor <;> [ring; constructor <;> ring]

/-- This point disproves the naive assertion that the resulting four-square
shape has no nonconstant positive rational solution. -/
theorem nonconstant_positive_square_pattern :
    (3:ℕ)^2+31*136 = 65^2 ∧
    (3:ℕ)^2+37*136 = 71^2 ∧
    (3:ℕ)^2+72*136 = 99^2 := by norm_num

#print axioms index_product
#print axioms distance_product
#print axioms groupP_identities
#print axioms nonconstant_positive_square_pattern
end Erdos672TwoCenterObstacles
