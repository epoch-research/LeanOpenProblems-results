import Submission.Router
namespace E571

def seg {V : Type*} {j : ℕ} (a l : ℕ) (h : a + l ≤ j) (p : PFrame V j) : PFrame V l :=
  fun i => p ⟨a + i.val, by omega⟩

open Classical in
noncomputable def fib {V : Type*} {j : ℕ} (A : Finset (PFrame V j)) (x y : V) :=
  A.filter (fun p => p 0 = x ∧ p (Fin.last j) = y)
end E571
