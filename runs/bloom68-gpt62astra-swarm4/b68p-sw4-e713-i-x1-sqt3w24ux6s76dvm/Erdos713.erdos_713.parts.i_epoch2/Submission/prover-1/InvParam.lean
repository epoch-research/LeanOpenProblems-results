import Submission.InvBase
namespace Inv713
open SimpleGraph Finset
open scoped Classical
noncomputable section
/-- Choices for the flag inverse. `invL` is also `trimL`, locally redeclared to keep the base lean. -/
def invL (n : ℕ) : ℕ := ⌈(n:ℝ)^(1/16:ℝ)⌉₊
def invK (n : ℕ) : ℕ := ⌈(n:ℝ)^(3/1000:ℝ)⌉₊
def invD (n : ℕ) : ℕ := ⌈(n:ℝ)^(505/1000:ℝ)⌉₊
def invS (n : ℕ) : ℕ := ⌈(n:ℝ)^(499/1000:ℝ)⌉₊
def invB (n : ℕ) : ℕ := ⌈(n:ℝ)^(1/50:ℝ)⌉₊
def invP (n : ℕ) : ℝ := (n:ℝ)^(3/2:ℝ)
variable {V : Type*} [Fintype V]
def invCliques (G : SimpleGraph V) (U : Finset V) (b r : ℕ) : Finset (Finset V) :=
  univ.filter (fun Q : Finset V ↦ Q.card = r ∧ rich G U b 5 Q)
@[simp] theorem mem_invCliques {G : SimpleGraph V} {U : Finset V} {b r : ℕ} {Q : Finset V} :
    Q ∈ invCliques G U b r ↔ Q.card = r ∧ rich G U b 5 Q := by simp [invCliques]
end
end Inv713
