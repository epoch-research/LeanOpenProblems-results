import FormalConjecturesUtil

/-! # Basic objects for dyadic projection of a signed sieve discrepancy -/

namespace Box8

/-- A complete prime dyad; do not clip it to an endpoint's sieving constraints. -/
def primeDyad (b : ℕ) : Finset ℕ := (Finset.Ico (2^b) (2^(b+1))).filter Nat.Prime

/-- Product of the lower dyad endpoints, used in the numeric cofactor cap. -/
def widths (a : List ℕ) : ℕ := (a.map (2 ^ ·)).prod

/-- Full number of prime tuples in a list of dyads, including unordered or repeated primes. -/
def volume (a : List ℕ) : ℕ := (a.map (fun b => (primeDyad b).card)).prod

/-- Group a numerical term by all dyads and the undissected cofactor `j`. -/
def key (x : List ℕ × ℕ) : List ℕ × ℕ := (x.1.map Nat.log2, x.2)

end Box8
