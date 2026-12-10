import FormalConjecturesUtil

/-! Arithmetic vocabulary for finite sets whose pairwise sums have prescribed prime support. -/

namespace Erdos126

/-- Every prime divisor of `m` belongs to `S`. -/
def Supported (S : Finset ℕ) (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S

/-- All sums of distinct members of `A` are supported on `S`. -/
def SumSupported (A S : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Supported S (a + b)

lemma Supported.of_dvd {S : Finset ℕ} {a b : ℕ} (hb : Supported S b)
    (hab : a ∣ b) : Supported S a := by
  intro p hp hpa
  exact hb p hp (hpa.trans hab)

lemma SumSupported.mono {A B S : Finset ℕ} (h : SumSupported A S) (hBA : B ⊆ A) :
    SumSupported B S := by
  intro a ha b hb hab
  exact h a (hBA ha) b (hBA hb) hab

lemma supported_iff_primeFactors_subset {S : Finset ℕ} {m : ℕ} (hm : m ≠ 0) :
    Supported S m ↔ m.primeFactors ⊆ S := by
  constructor
  · intro h p hp
    exact h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
  · intro h p hp hpm
    exact h (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩)

/-- The number of non-self-opposite congruence levels for the sum `a + b` at `p`. -/
def excess (p a b : ℕ) : ℕ :=
  padicValNat p (a + b) - padicValNat p (2 * a)

end Erdos126
