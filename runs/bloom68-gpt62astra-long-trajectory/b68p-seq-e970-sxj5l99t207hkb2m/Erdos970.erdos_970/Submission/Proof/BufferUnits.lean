import Submission.Proof.BufferDefs

/-! # Units and a nonnegative income on the centered tree -/
namespace Erdos970.Research.Brun.Edge.Buffer
open Real
noncomputable section

/-- Slight inflation towards shorter nodes. At the root this is the ordinary
secondary unit. `L` denotes the log length of the root. -/
def tilt (L T : ℝ) : ℝ := secondaryUnit T * (L / log T)^(1/100 : ℝ)

def unit (L T s : ℝ) : ℝ := tilt L T * wt s

/-- A true count at an even exit, a nonnegative saving from the nominal cap
at an odd exit. The argument `σ` is the exit sign (opposite to its parent).
The conductor `d` and length `T` are those of the parent. -/
def income (σ T : ℝ) (p d : ℕ) (a : ℤ) (m : ℕ) : ℝ :=
  let S : ℝ := (liv (Nat.primesBelow p) (d*p) a m).card
  if σ = 1 then S else max 0 (2*primaryUnit (T/p) - S)

theorem income_nonneg (σ T : ℝ) (p d : ℕ) (a : ℤ) (m : ℕ) : 0 ≤ income σ T p d a m := by
  unfold income; split_ifs
  · exact Nat.cast_nonneg _
  · exact le_max_left ..

end
end Erdos970.Research.Brun.Edge.Buffer
