import FormalConjecturesUtil

/-! Arithmetic definitions used in the pairwise-sum support estimates. -/

namespace SumSupport

def Positive (A : Finset ℕ) : Prop := ∀ a ∈ A, 0 < a

def Supported (S : Finset ℕ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S

def SumSupported (A S : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Supported S (a + b)

def PrimeSet (S : Finset ℕ) : Prop := ∀ p ∈ S, p.Prime

def Primitive (A : Finset ℕ) : Prop := A.gcd id = 1

/-- The logarithm of the part of a pair sum not shared with its difference. -/
noncomputable def cost (a b : ℕ) : ℝ :=
  Real.log ((a + b : ℕ) : ℝ) - Real.log ((Nat.gcd (a + b) (Nat.dist a b) : ℕ) : ℝ)

lemma Supported.of_dvd {S : Finset ℕ} {m n : ℕ}
    (hn : Supported S n) (hmn : m ∣ n) : Supported S m :=
  fun p hp hpm => hn p hp (hpm.trans hmn)

lemma Supported.primeFactors_subset {S : Finset ℕ} {n : ℕ}
    (h : Supported S n) : n.primeFactors ⊆ S := by
  intro p hp
  exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

lemma supported_of_primeFactors_subset {S : Finset ℕ} {n : ℕ}
    (hn : n ≠ 0) (h : n.primeFactors ⊆ S) : Supported S n := by
  intro p hp hpn
  exact h (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)

lemma SumSupported.mono {A B S : Finset ℕ} (h : SumSupported A S)
    (hBA : B ⊆ A) : SumSupported B S :=
  fun a ha b hb hab => h a (hBA ha) b (hBA hb) hab

lemma Positive.mono {A B : Finset ℕ} (h : Positive A) (hBA : B ⊆ A) : Positive B :=
  fun a ha => h a (hBA ha)

@[simp] lemma cost_self (a : ℕ) : cost a a = 0 := by simp [cost]

lemma cost_comm (a b : ℕ) : cost a b = cost b a := by
  simp only [cost, Nat.add_comm a b, Nat.dist_comm a b]

end SumSupport
