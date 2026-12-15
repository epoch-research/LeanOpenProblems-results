import Submission.Graph
import Submission.Trunc
import Submission.Div
/-! Factorial markers and their divisor expansion. -/
noncomputable section
namespace E821.Band
open Finset Real
open scoped Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

def marks (n : ℕ) := b.hits univ n
lemma marks_mem (n : ℕ) (p : b.Pr) : p ∈ b.marks n ↔ p.val ∣ n := by
  simp only [marks, hits, mem_filter, mem_univ, Pi.natCast_apply, true_and, ZMod.natCast_eq_zero_iff]

def mark (i n : ℕ) : ℝ :=
  ((b.marks n).card.descFactorial i : ℝ) / b.L^i * (2^((b.marks n).card-i))⁻¹

def score (i r : ℕ) : ℝ := (r.descFactorial i : ℝ) / b.L^i * (-1/2:ℝ)^(r-i)

def small (t : ℕ) := (univ : Finset (Finset b.Pr)).filter (fun S => S.card ≤ t)

def approx (i t : ℕ) (n : ℕ) : ℝ :=
  ∑ S ∈ b.small t, if b.cardP S ∣ n then b.score i S.card else 0

def ave (i t : ℕ) : ℝ := ∑ S ∈ b.small t, b.score i S.card / b.cardP S

def main : ℝ := ∏ p : b.Pr, (1 - 1/(2*(p.val:ℝ)))

/-- Physical compensation on a set T of marked slots. -/
def ticket (T : Finset ι) (s : b.Labels ι) (u : ℕ) : ℝ :=
  if Set.InjOn s T ∧ b.prod T s ∣ u then (b.prod T s : ℝ) else 0

def stamp (T : Finset ι) (s : b.Labels ι) (u : ℕ) :=
  b.ticket T s u * (2^((b.marks u).card-T.card):ℝ)⁻¹
end E821.Band
