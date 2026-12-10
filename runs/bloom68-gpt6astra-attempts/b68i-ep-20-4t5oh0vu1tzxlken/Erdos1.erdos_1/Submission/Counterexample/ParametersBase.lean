import FormalConjecturesUtil

/-!
# Recursive parameters for the counterexample family

`dim` counts the weights and `cubeSize` counts their subsets. The modulus density
satisfies a quadratic recurrence tending to zero. `multiplier` provides a
coprime change of residues with small, compatible integer representatives.
-/

namespace Erdos1Counterexample

def dim : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * dim k + 1

def cubeSize : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 * cubeSize k ^ 2

def modulus : ℕ → ℕ
  | 0 => 1
  | k + 1 => modulus k * (2 * cubeSize k - modulus k)

def multiplier : ℕ → ℕ
  | 0 => 1
  | k + 1 => multiplier k * (cubeSize k - modulus k)

def alpha (k : ℕ) : ℕ := 2 * (cubeSize k - modulus k)
def beta (k : ℕ) : ℕ := 2 * cubeSize k
def radix (k : ℕ) : ℕ := 2 * cubeSize k - modulus k

end Erdos1Counterexample
