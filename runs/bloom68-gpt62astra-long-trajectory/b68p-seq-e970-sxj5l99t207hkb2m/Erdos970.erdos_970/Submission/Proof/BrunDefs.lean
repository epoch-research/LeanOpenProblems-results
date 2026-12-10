import Submission.Proof.JacobsthalPartial

/-! Shared definitions for a finite, blockwise Brun sieve on an integer interval. -/

namespace Erdos970.Research.Brun
open Finset

def liv (s : Finset ℕ) (d : ℕ) (a : ℤ) (m : ℕ) : Finset ℤ :=
  (Ico a (a + m)).filter (fun x => d ∣ x.natAbs ∧ ∀ p ∈ s, ¬ p ∣ x.natAbs)

noncomputable def vol (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - (p : ℝ)⁻¹)
noncomputable def aug (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 + 2 * (p : ℝ)⁻¹)
def denom (A : Finset ℕ) : ℕ := ∏ p ∈ A, p
def cut (P : Finset ℕ) (t : ℕ) : Finset (Finset ℕ) := P.powerset.filter (fun A => A.card ≤ t)
noncomputable def altCount (s P : Finset ℕ) (u d : ℕ) (a : ℤ) (m : ℕ) : ℝ :=
  ∑ A ∈ cut P u, (-1 : ℝ)^A.card * ((liv s (d*denom A) a m).card : ℝ)

/-- Relative main-term error plus absolute boundary error, uniformly in all coprime rows. -/
def Approx (s : Finset ℕ) (δ E : ℝ) : Prop := ∀ d : ℕ, 0 < d → (∀ p ∈ s, d.Coprime p) →
  ∀ (a : ℤ) (m : ℕ), |((liv s d a m).card : ℝ) - (m : ℝ)/d * vol s| ≤ (m : ℝ)/d * vol s * δ + E

def scale (j : ℕ) : ℕ := 2^(2^j)
def upTo (s : Finset ℕ) (j : ℕ) : Finset ℕ := s.filter (· ≤ scale j)
def block (s : Finset ℕ) (j : ℕ) : Finset ℕ :=
  s.filter (fun p => p ≤ scale j ∧ (j = 0 ∨ scale (j-1) < p))

end Erdos970.Research.Brun
