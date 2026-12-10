import FormalConjecturesUtil

/-! Projective heights and mixed residue classes for the restricted sums problem. -/
namespace Erdos126

/-- Largest entry in the primitive pair proportional to `(a,b)`. -/
def ht (a b : ℕ) : ℕ := max (a / a.gcd b) (b / a.gcd b)
noncomputable def lh (a b : ℕ) : ℝ := Real.log (ht a b)

def SumSupported (A S : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S

def levels (A : Finset ℕ) : Finset ℕ := Finset.Icc 1 (2 * A.sup id)

/-- Label of a residue modulo `q`, up to sign. -/
def orbit (q a : ℕ) : ℕ := min (a % q) (q - a % q)

/-- The opposite residue is different and represented. -/
def active (A : Finset ℕ) (q a : ℕ) : Prop := ¬q ∣ 2*a ∧ ∃ b ∈ A, q ∣ a+b

def together (A : Finset ℕ) (q a b : ℕ) : Prop :=
  active A q a ∧ active A q b ∧ orbit q a = orbit q b

noncomputable def shared (A : Finset ℕ) (q a b : ℕ) : ℝ := by
  classical exact if together A q a b then 1 else 0

/-- Sign at the first prime-power modulus at which `a` is not self-opposite. -/
def sgn (p a : ℕ) : ℝ :=
  let q := p ^ ((2*a).factorization p + 1)
  if 2*(a % q) < q then 1 else -1

/-- Absolute (unsigned) mixed-node kernel for one prime. -/
noncomputable def weight (A : Finset ℕ) (p a b : ℕ) : ℝ :=
  Real.log p * ∑ k ∈ levels A, shared A (p^k) a b
/-- Signed mixed-node kernel for one prime. -/
noncomputable def kernel (A : Finset ℕ) (p a b : ℕ) : ℝ :=
  sgn p a * sgn p b * weight A p a b

/-- Local rules for the kernel, separated from the counting and Gram inequalities. -/
structure ResidueRules : Prop where
  signed_le (A : Finset ℕ) (p k a b : ℕ) (hp : p.Prime) (hk : 0 < k)
      (ha : a ∈ A) (hb : b ∈ A) (hpa : 0 < a) (hpb : 0 < b) (hne : a ≠ b) :
    sgn p a * sgn p b * shared A (p^k) a b ≤
      (if p^k ∣ a.dist b then (1:ℝ) else 0) - (if p^k ∣ a+b then (1:ℝ) else 0)
  of_opp (A : Finset ℕ) (p k a b : ℕ) (hp : p.Prime) (hk : 0 < k)
      (ha : a ∈ A) (hb : b ∈ A) (hpa : 0 < a) (hpb : 0 < b) (hne : a ≠ b)
      (hs : p^k ∣ a+b) (hd : ¬p^k ∣ a.dist b) : shared A (p^k) a b = 1

end Erdos126
