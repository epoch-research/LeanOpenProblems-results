import Submission.PrimeProgress

/-!
# Soundness of the finite sieve for Erdős 647

All results here are necessary conditions for a hypothetical witness, not
existence or nonexistence claims.  The finite certificate stores, for each
multiplier, either a proper divisor of one of five forced prime forms or an
explicit exception.  The divisor need not itself be prime.
-/

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

namespace Erdos647Bound

/-- The first 24 offset inequalities, a necessary condition for a full witness. -/
def Good24 (n : ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 24 → σ 0 (n - d) ≤ d + 2

theorem good24_of_sup (n : ℕ) (hn : 24 ≤ n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : Good24 n := by
  intro d hd hd24
  exact (Erdos647Research.sup_iff_offsets n).mp h d hd (le_trans hd24 hn)

def M : ℕ := 360360

/-- The first five of the six prime forms proved in `Submission.PrimeProgress`. -/
def quotient (k i : ℕ) : ℕ :=
  match i with
  | 0 => 360360 * k - 1
  | 1 => 180180 * k - 1
  | 2 => 120120 * k - 1
  | 3 => 90090 * k - 1
  | _ => 60060 * k - 1

def FivePrimes (k : ℕ) : Prop :=
  (quotient k 0).Prime ∧ (quotient k 1).Prime ∧ (quotient k 2).Prime ∧
  (quotient k 3).Prime ∧ (quotient k 4).Prime

theorem quotient_prime_of_five (k i : ℕ) (hi : i < 5) (h : FivePrimes k) :
    (quotient k i).Prime := by
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  interval_cases i <;> assumption

def exceptions : List ℕ :=
  [9, 53, 536, 1870, 3937, 3942, 5642, 7053, 9328, 9968, 12450, 12508,
    16058, 17047, 21512, 24087, 27037]

/-- A zero code denotes an exception.  Otherwise `c/5` is a proper divisor
of the quotient indexed by `c%5`. -/
def Valid (k c : ℕ) : Prop :=
  (c = 0 ∧ k ∈ exceptions) ∨
    (c ≠ 0 ∧ 1 < c / 5 ∧ c / 5 < quotient k (c % 5) ∧
      quotient k (c % 5) % (c / 5) = 0)

instance (k c : ℕ) : Decidable (Valid k c) := by
  unfold Valid
  infer_instance

theorem valid_fiveprime_exception (k c : ℕ) (hc : Valid k c)
    (hp : FivePrimes k) : k ∈ exceptions := by
  rcases hc with ⟨_, he⟩ | ⟨_, hlow, hhigh, hmod⟩
  · exact he
  · have hi : c % 5 < 5 := Nat.mod_lt _ (by decide)
    have hq := quotient_prime_of_five k (c % 5) hi hp
    have hdvd : c / 5 ∣ quotient k (c % 5) := Nat.dvd_of_mod_eq_zero hmod
    have hh := (Nat.dvd_prime hq).mp hdvd
    omega

def check : ℕ → List ℕ → Bool
  | _, [] => true
  | start, c :: cs => decide (Valid start c) && check (start + 1) cs

def lookup : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, j + 1 => lookup cs j

theorem check_correct (start : ℕ) (cs : List ℕ) (h : check start cs = true) :
    ∀ j, j < cs.length → Valid (start + j) (lookup cs j) := by
  induction cs generalizing start with
  | nil => simp
  | cons c cs ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    cases j with
    | zero => simpa [lookup] using h.1
    | succ j =>
      have hj' : j < cs.length := by simp only [List.length_cons] at hj; omega
      have hh := ih (start + 1) h.2 j hj'
      simpa [lookup, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

/-- The exact witness hypothesis implies all five forms used by the sieve.
This uses the existing six-prime theorem, rather than an external proof. -/
theorem witness_gives_five (k : ℕ) (hn : 24 < M * k)
    (h : (⨆ m : Fin (M * k), (m : ℕ) + σ 0 m) ≤ M * k + 2) : FivePrimes k := by
  obtain ⟨h1, h2, h3, h4, h6, _h12⟩ :=
    Erdos647PrimeConsequence.witness_six_primes (M * k) hn h
  have he2 : (M * k - 2) / 2 = 180180 * k - 1 := by dsimp [M]; omega
  have he3 : (M * k - 3) / 3 = 120120 * k - 1 := by dsimp [M]; omega
  have he4 : (M * k - 4) / 4 = 90090 * k - 1 := by dsimp [M]; omega
  have he6 : (M * k - 6) / 6 = 60060 * k - 1 := by dsimp [M]; omega
  exact ⟨by simpa [quotient, M] using h1,
    by simpa [quotient, he2] using h2,
    by simpa [quotient, he3] using h3,
    by simpa [quotient, he4] using h4,
    by simpa [quotient, he6] using h6⟩

end Erdos647Bound
