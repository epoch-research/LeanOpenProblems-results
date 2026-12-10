import Submission.Model
 
/-! The normalized terms and signed leading-unit encodings. -/

namespace E126Aux

def redPlus (a b : ℕ) : ℕ := (a+b) / (a.gcd b)
def redMinus (a b : ℕ) : ℕ := (Nat.dist a b) / (a.gcd b)
def trim (p : ℕ) : ℕ := if p=2 then 1 else 0
def plusDepth (p a b : ℕ) : ℕ := (redPlus a b).factorization p - trim p

def arCode (p k a : ℕ) : ℕ × ZMod (p ^ (k + 1 + trim p)) :=
  (a.factorization p, (ordCompl[p] a : ℕ))
def arOpp (p k : ℕ) (z : ℕ × ZMod (p ^ (k + 1 + trim p))) : ℕ × ZMod (p ^ (k + 1 + trim p)) :=
  (z.1, -z.2)

lemma arOpp_involutive (p k : ℕ) : Function.Involutive (arOpp p k) :=
  fun ⟨v, u⟩ ↦ by simp [arOpp]

end E126Aux
