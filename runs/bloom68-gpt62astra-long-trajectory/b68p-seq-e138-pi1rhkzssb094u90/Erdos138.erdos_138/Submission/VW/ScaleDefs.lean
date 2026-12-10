import Submission.VW.Costs

/-! A cofinal sequence of test lengths, with enough room between the two scales. -/
namespace VW

def len (m n : ℕ) := 8*(m^2)*n^4
def mult (n : ℕ) := (n.factorial)^n
def low (A n : ℕ) := A^(128*n^4)
/-- Growth bounds for the two dictionaries, on the chosen lengths. -/
def DictSupply (A m : ℕ) : Prop := ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
  ∀ p : ℕ, p ≤ 2*low A n →
    localBound (m^2) (len m n) ((len m n)^3) (p^(m^2)) ≤ (n+1)^C ∧
    totalBound (m^2) (len m n) (mult n) ((len m n)^3) (p^(m^2)) ≤ 2^(C*n^3)
end VW
