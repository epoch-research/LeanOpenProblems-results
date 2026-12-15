import Submission.LowerTrdegCanonical
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Sum

/-!
# Counting the generic polynomial coefficients

Stars and bars identifies the finite monomial index used throughout the
interpolation proof with the binomial coefficient in the note.
-/

open Finset
open scoped BigOperators

namespace E571LowerTrdeg

/-- Exponent vectors of exactly one total degree. -/
abbrev HomogeneousExponent (σ : Type*) (d : ℕ) :=
  {m : σ →₀ ℕ // m.sum (fun _ e => e) = d}

noncomputable instance (σ : Type*) [Fintype σ] (d : ℕ) : Fintype (HomogeneousExponent σ d) := by
  classical
  exact Fintype.ofEquiv (Sym σ d) (Sym.equivNatSum σ d)

/-- Exact-degree exponent vectors are multisets. -/
theorem homogeneousExponent_card (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (HomogeneousExponent σ d) = Nat.multichoose (Fintype.card σ) d := by
  classical
  let e : Sym σ d ≃ HomogeneousExponent σ d := Sym.equivNatSum σ d
  calc
    _ = Fintype.card (Sym σ d) := (Fintype.card_congr e).symm
    _ = _ := Sym.card_sym_eq_multichoose σ d

/-- Split a bounded exponent vector according to its exact total degree. -/
def boundedExponentEquiv (σ : Type*) (d : ℕ) :
    Monomial σ d ≃ (Σ k : Fin (d + 1), HomogeneousExponent σ k) where
  toFun m := ⟨⟨m.1.sum (fun _ e => e), Nat.lt_succ_of_le m.2⟩, ⟨m.1, rfl⟩⟩
  invFun m := ⟨m.2.1, by rw [m.2.2]; exact Nat.le_of_lt_succ m.1.2⟩
  left_inv m := by apply Subtype.ext; rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
    cases hm
    rfl

/-- Number of monomials of total degree at most `d` in `|σ|` variables. -/
theorem monomial_card (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Monomial σ d) = Nat.choose (Fintype.card σ + d) d := by
  classical
  calc
    Fintype.card (Monomial σ d) =
        ∑ k : Fin (d + 1), Fintype.card (HomogeneousExponent σ k) := by
          rw [Fintype.card_congr (boundedExponentEquiv σ d), Fintype.card_sigma]
    _ = ∑ k ∈ Finset.range (d + 1), Nat.multichoose (Fintype.card σ) k := by
      simp_rw [homogeneousExponent_card]
      exact Fin.sum_univ_eq_sum_range _ _
    _ = Nat.choose (Fintype.card σ + d) d := by
      rw [Nat.sum_range_multichoose]
      rw [← Nat.choose_symm_add, Nat.add_comm d (Fintype.card σ)]

/-- The note's exact coefficient count `M = a * binom(2b + D, D)`. -/
theorem generic_coefficient_card (a b d : ℕ) :
    Fintype.card (Fin a × Monomial (Fin b ⊕ Fin b) d) =
      a * Nat.choose (2 * b + d) d := by
  simp [Fintype.card_prod, monomial_card, two_mul]

/-- The same count when polynomial labels are the nonroot vertices. -/
theorem generic_coefficient_card_finset {W : Type*} [DecidableEq W]
    (U : Finset W) (b d : ℕ) :
    Fintype.card (↥U × Monomial (Fin b ⊕ Fin b) d) =
      U.card * Nat.choose (2 * b + d) d := by
  simp [Fintype.card_prod, monomial_card, two_mul]

#print axioms monomial_card
#print axioms generic_coefficient_card
#print axioms generic_coefficient_card_finset

end E571LowerTrdeg
