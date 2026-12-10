import Submission.Counterexample.ParametersBase

/-!
# Boolean trees and their scalar evaluations

The observation records the difference of child counts recursively, omitting
the root bit. A front is the minimum-count representative of its observation.
The canonical and compact evaluations are defined by explicit integer recurrences.
-/

namespace Erdos1Counterexample

def Cube : ℕ → Type
  | 0 => Bool
  | k + 1 => Cube k × Bool × Cube k

instance cubeFintype (k : ℕ) : Fintype (Cube k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ k ih =>
    letI : Fintype (Cube k) := ih
    exact inferInstanceAs (Fintype (Cube k × Bool × Cube k))

def count : (k : ℕ) → Cube k → ℕ
  | 0, b => b.toNat
  | k + 1, (l, b, r) => count k l + b.toNat + count k r

def Observation : ℕ → Type
  | 0 => Unit
  | k + 1 => ℤ × Observation k × Observation k

def observe : (k : ℕ) → Cube k → Observation k
  | 0, _ => ()
  | k + 1, (l, _, r) => ((count k l : ℤ) - count k r, observe k l, observe k r)

def IsFront : (k : ℕ) → Cube k → Prop
  | 0, b => b = false
  | k + 1, (l, b, r) => b = false ∧ (IsFront k l ∨ IsFront k r)

noncomputable def fronts (k : ℕ) : Finset (Cube k) := by
  classical
  exact Finset.univ.filter (IsFront k)

def canonical : (k : ℕ) → Cube k → ℕ
  | 0, b => b.toNat
  | k + 1, (l, b, r) =>
      alpha k * canonical k l + modulus (k + 1) * b.toNat + beta k * canonical k r

def compact : (k : ℕ) → Cube k → ℤ
  | 0, _ => 0
  | k + 1, (l, _, r) =>
      -(multiplier k : ℤ) * canonical k l + (radix k : ℤ) * compact k r +
        (multiplier k : ℤ) * canonical k r

def value (k : ℕ) (x : Cube k) : ℤ := (modulus k : ℤ) * count k x + compact k x

end Erdos1Counterexample
