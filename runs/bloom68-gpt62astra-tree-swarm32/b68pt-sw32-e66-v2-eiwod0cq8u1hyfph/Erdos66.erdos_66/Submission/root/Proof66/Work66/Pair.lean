import Submission.Proof66.Work66.Local
/-! Candidate representations and their cell kernels. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
noncomputable section
namespace E66.Layout
variable (L : Layout)
def truePairs (i j n : ℕ) : Finset (ℕ×ℕ) := by
  classical
  exact (Finset.HasAntidiagonal.antidiagonal n).filter fun q =>
    L.InStage i q.1 ∧ L.InStage j q.2 ∧ L.eligible i q.1 ∧ L.eligible j q.2

@[simp] theorem mem_truePairs {i j n a b : ℕ} : (a,b)∈L.truePairs i j n ↔
    a+b=n ∧ L.InStage i a ∧ L.InStage j b ∧ L.eligible i a ∧ L.eligible j b := by
  classical
  simp [truePairs,Finset.HasAntidiagonal.mem_antidiagonal]

/-- In the same stage split the cells at the midpoint of the target. The middle cells
which straddle the split contribute a bounded error. -/
def sides (i j n h g : ℕ) : Prop := i<j ∨
    (i = j ∧ h<n / L.M i / 2 ∧ n / L.M i / 2 ≤ g)

def nearPairs (i j n : ℕ) : Finset (ℕ×ℕ) := by
  classical
  exact (L.truePairs i j n).filter fun q => L.M j ≤ q.1 ∧ L.sides i j n (L.cell i q.1) (L.cell j q.2)

def goodPairs (i j n : ℕ) : Finset (ℕ×ℕ) := by
  classical
  exact (L.nearPairs i j n).filter fun q => L.regularPair i j q.1 q.2

def badPairs (i j n : ℕ) : Finset (ℕ×ℕ) := L.nearPairs i j n \ L.goodPairs i j n

/-- Multiplicity contributed by two specified enabled cell states to a candidate family. -/
def pairKernel (i j : ℕ) (T : Finset (ℕ × ℕ)) (h g : ℕ) (u : L.State i) (v : L.State j) : ℕ := by
  classical
  exact (T.filter fun q => L.cell i q.1=h ∧ L.cell j q.2=g ∧ L.want i q.1=u ∧ L.want j q.2=v).card

/-- Number of candidates actually selected by the random cell labels. -/
def chosen (i j : ℕ) (T : Finset (ℕ × ℕ)) (ω : L.Sample) : ℕ := by
  classical
  exact (T.filter fun q => ω (i,L.cell i q.1)=some (L.want i q.1) ∧
    ω (j,L.cell j q.2)=some (L.want j q.2)).card

end E66.Layout
