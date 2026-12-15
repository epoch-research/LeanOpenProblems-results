import Submission.Erdos68FixedPoint

/-!
# Chunked evaluation of the fixed-point loop

These composition lemmas allow independently kernel-checked finite chunks to
be chained without reducing the whole large recurrence in a single kernel
conversion.  Any proposed intermediate checkpoint remains just data until a
kernel proof verifies the corresponding step.
-/

namespace Erdos68FixedPoint

/-- One fixed-point step after the term indexed `k+2`. -/
def roundedStep (W M k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let f := (k + 3) * p.1
  (f, (p.2 + W / (f - 1)) % M)

/-- Evaluate a given number of steps from an arbitrary checkpoint. -/
def roundedAdvance (W M : ℕ) : ℕ → ℕ → (ℕ × ℕ) → (ℕ × ℕ)
  | _, 0, p => p
  | start, count + 1, p =>
    roundedAdvance W M (start + 1) count (roundedStep W M start p)

lemma roundedLoop_succ_as_step (W M k : ℕ) :
    roundedLoop W M (k + 1) = roundedStep W M k (roundedLoop W M k) := by
  cases h : roundedLoop W M k with
  | mk f z => simp [roundedLoop, roundedStep, h]

/-- Advancing from the true state gives the true later state. -/
theorem roundedAdvance_from_loop (W M start count : ℕ) :
    roundedAdvance W M start count (roundedLoop W M start) =
      roundedLoop W M (start + count) := by
  induction count generalizing start with
  | zero => simp [roundedAdvance]
  | succ count ih =>
    rw [roundedAdvance, ← roundedLoop_succ_as_step, ih]
    congr 1
    omega

/-- A verified checkpoint and a verified chunk imply the next checkpoint. -/
theorem roundedAdvance_proves_loop (W M start count : ℕ) (p q : ℕ × ℕ)
    (hp : roundedLoop W M start = p) (hq : roundedAdvance W M start count p = q) :
    roundedLoop W M (start + count) = q := by
  rw [← roundedAdvance_from_loop, hp]
  exact hq

#print axioms roundedAdvance_proves_loop

end Erdos68FixedPoint
