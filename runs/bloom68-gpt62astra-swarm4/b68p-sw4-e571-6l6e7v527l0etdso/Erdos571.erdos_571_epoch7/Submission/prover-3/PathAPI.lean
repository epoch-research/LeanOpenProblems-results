import Submission.Router
/-! # Consecutive path segments. -/
namespace E571
variable {V : Type*}
def seg {j : ℕ} (a l : ℕ) (h : a + l ≤ j) (p : PFrame V j) : PFrame V l :=
  fun i => p ⟨a+i.val, by omega⟩
open Classical in
noncomputable def fib {j : ℕ} (A : Finset (PFrame V j)) (x y : V) : Finset (PFrame V j) :=
  A.filter fun p => p 0=x ∧ p (Fin.last j)=y
end E571
