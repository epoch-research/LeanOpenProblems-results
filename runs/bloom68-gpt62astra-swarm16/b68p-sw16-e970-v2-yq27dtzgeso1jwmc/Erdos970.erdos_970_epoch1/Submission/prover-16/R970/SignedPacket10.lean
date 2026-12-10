import Mathlib

/-! # Modulus-indexed signed endpoint data for a clean physical tag

This proposition can be proved on the endpoint producer without importing the
annular sieve, rational graph mean, or their merged consumer. Both signs of the
mode and both physical endpoints are required. -/
namespace Erdos970.SignedPacket10
open Finset Real
noncomputable section

/-- The same annular prime moduli as the sieve, without an import coupling. -/
def core (Q : ℝ) := (⌊(2*Q)^(1/3:ℝ)⌋₊.primesLE) ∪
  ((⌊Q^(2/5:ℝ)⌋₊.primesLE) \ (⌊Q^(3/8:ℝ)⌋₊.primesLE))

/-- Conventional additive character. -/
def ch (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

/-- Definitionally the producer's `signedListMean`, on the original full list
of moduli and on each combined digit, with no factorization of the label. -/
def mean (G : Finset (List ℕ)) (m P h : ℕ) (z k : ℤ) (e : ℝ) : ℂ :=
  (∑ g ∈ G, let N := m*P*g.prod*h
    ch ((k:ℝ)*(((z : ZMod N).val : ℝ) - e) / N)) / G.card

abbrev rawFits (B : ℚ) (P : ℕ) (a : ℤ) : Prop := (B.den:ℤ)*a ≡ B.num [ZMOD (P:ℤ)]

abbrev rawEco (H m : ℕ) (rm : ℤ) (B : ℚ) : Prop :=
  ((((B-rm)/m).den : ℕ) : ℝ)*(1+|(B:ℝ)|/(H:ℝ)) ≤ (H:ℝ)^(1/1000:ℝ)

/-- All modes with one absolute exceptional bound and one source. The graph and
sieve estimates are *not* hypotheses of this predicate. -/
def Clean (H J K m : ℕ) (Q R : ℝ) (ps : Finset ℕ) (gs : Finset (List ℕ)) (z : ℤ) : Prop :=
  ∃ (src : Option ℚ) (E : Finset ℕ),
    (∀ B ∈ src, rawEco H m (((z : ZMod m).val : ℕ) : ℤ) B) ∧
    (E.card : ℝ) ≤ R*(H:ℝ)^(-1/12500:ℝ) ∧
    ∀ P ∈ ps, (∀ B ∈ src, ¬ rawFits B P z) → P ∉ E →
      ∀ h, Squarefree h → h.primeFactors ⊆ core Q → h ≤ ⌊Q⌋₊^J →
      ∀ k : ℤ, k ≠ 0 → (k.natAbs : ℝ) ≤ (log H)^K → ∀ t : ℕ, t = 0 ∨ t = H →
        ‖mean gs m P h z k t‖ ≤ 1/(log H)^K

end
end Erdos970.SignedPacket10
