import Submission.ESSbase

/-! # Comparison blocks of scan prefixes -/

namespace ESS

/-- The original scan places label `b+1` after the block searched at step `b`. -/
def originalSteps (m : ℕ) : List (ℕ × ℕ) := (List.range (m+1)).map fun b => (b,b+1)

/-- Interleave failed comparison blocks and selected vertex labels, then append the unparsed tail. -/
def assemble {V : Type*} (v : ℕ → V) (B : ℕ → List V) : List (ℕ × ℕ) → List V → List V
  | [], tail => tail
  | (b,t)::steps, tail => B b ++ v t :: assemble v B steps tail

end ESS
