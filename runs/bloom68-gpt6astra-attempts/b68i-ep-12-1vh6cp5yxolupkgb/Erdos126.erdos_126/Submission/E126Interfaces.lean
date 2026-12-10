import FormalConjecturesUtil

/-!
Compiled data contracts, NOT construction theorems. Fields record what later modules must prove.
These are safe to elaborate without asserting that such certificates exist for rational cliques.
-/
namespace E126Architecture.Interfaces
open Finset

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]

def IsLaminar (C : Finset (Finset I)) : Prop :=
  ∀ s ∈ C, ∀ t ∈ C, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

/-- A finite leaf ordering with endpoint certificates. Endpoints are natural numbers,
not `Fin n`, so the right endpoint `n` is available. -/
structure IntervalOrder (C : Finset (Finset I)) where
  enumerate : Fin (Fintype.card I) ≃ I
  endpoints : ∀ s ∈ C, ∃ l u : ℕ, l ≤ u ∧ u ≤ Fintype.card I ∧
    ∀ j : Fin (Fintype.card I), enumerate j ∈ s ↔ l ≤ j.val ∧ j.val < u

/-- Threshold occurrences, not distinct carrier sets: repeats at different levels count. -/
structure SignedLaminarFamily (I P : Type*) [Fintype I] [DecidableEq I] [Fintype P] where
  count : P → ℕ
  carrier : (p : P) → Fin (count p) → Finset I
  sign : P → I → Bool
  weight : P → ℝ
  weight_nonneg : ∀ p, 0 ≤ weight p
  laminar : ∀ p, IsLaminar (Finset.univ.image (carrier p))

def signReal (s : Bool) : ℝ := if s then -1 else 1

lemma signReal_sq (s : Bool) : signReal s ^ 2 = 1 := by cases s <;> norm_num [signReal]

namespace SignedLaminarFamily
variable (G : SignedLaminarFamily I P)

noncomputable def unsigned (p : P) (c : Fin (G.count p)) (i : I) : ℝ :=
  if i ∈ G.carrier p c then 1 else 0

noncomputable def signed (p : P) (c : Fin (G.count p)) (i : I) : ℝ :=
  if i ∈ G.carrier p c then signReal (G.sign p i) else 0

noncomputable def primeGram (p : P) (i j : I) : ℝ :=
  ∑ c, G.weight p * G.signed p c i * G.signed p c j

noncomputable def Z (i j : I) : ℝ := ∑ p, G.primeGram p i j

noncomputable def totalMass : ℝ :=
  ∑ p, ∑ c, G.weight p * (G.carrier p c).card

noncomputable def largeMass (b : ℕ) : ℝ :=
  ∑ p, ∑ c, if 4 * b < (G.carrier p c).card then G.weight p * (G.carrier p c).card else 0

noncomputable def oppositeMass : ℝ :=
  ∑ p, ∑ c, G.weight p *
    ((G.carrier p c).filter (fun i ↦ G.sign p i = true)).card *
    ((G.carrier p c).filter (fun i ↦ G.sign p i = false)).card

end SignedLaminarFamily

/-- Arithmetic certificate needed by the universal compression theorem.
The construction is deliberately not asserted in this prototype. -/
structure ArithmeticCertificate (F : I → I → ℝ) where
  family : SignedLaminarFamily I P
  F_symm : ∀ i j, F i j = F j i
  F_diag : ∀ i, F i i = 0
  pair_mass : (∑ i, ∑ j, F i j) / 2 = family.oppositeMass
  offdiag_nonpos : ∀ i j, i ≠ j → family.Z i j ≤ 0

/-- Naturals suffice for the original problem; no common-denominator theorem is needed. -/
structure PositiveNatClique (I : Type*) [Fintype I] where
  value : I → ℕ
  positive : ∀ i, 0 < value i
  injective : Function.Injective value

/-- The thin interface for applying the many-anchor argument. -/
def ratioSum (q : ℚ) : ℕ := q.num.natAbs + q.den

def Supported (S : Finset ℕ) (n : ℕ) : Prop := n ≠ 0 ∧ n.primeFactors ⊆ S

def correction (n : ℕ) : ℕ := n / Nat.gcd 2 n

noncomputable def pairF (a b : ℚ) : ℝ :=
  if a = b then 0 else Real.log (correction (ratioSum (a / b)))

end E126Architecture.Interfaces
