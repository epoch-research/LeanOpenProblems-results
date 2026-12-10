import Submission.GraphCost

namespace EG184
noncomputable section
open scoped Classical

def N (F : Finset Edge) (A : Finset ℕ) (v : ℕ) : Finset ℕ := A.filter (fun x => ed v x ∈ F)
def common (F : Finset Edge) (A : Finset ℕ) (x y : ℕ) : Finset ℕ := N F A x ∩ N F A y
def inside (F : Finset Edge) (A : Finset ℕ) : Finset Edge := F.filter (fun e => ∀ v ∈ e, v ∈ A)
def between (F : Finset Edge) (A B : Finset ℕ) : Finset Edge := F.filter (fun e => (∃ x ∈ A, x ∈ e) ∧ ∃ y ∈ B, y ∈ e)
def friends (F : Finset Edge) (W : Finset ℕ) (q : ℕ) (A : Finset ℕ) (x : ℕ) : Finset ℕ :=
  A.filter (fun z => x ≠ z ∧ q ≤ (common F W x z).card)
def relays (F : Finset Edge) (W : Finset ℕ) (q : ℕ) (U : Finset ℕ) (x y : ℕ) : Finset ℕ :=
  friends F W q U x ∩ friends F W q U y

end
end EG184
