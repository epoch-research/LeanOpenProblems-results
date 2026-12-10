import Submission.PolynomialCoordinates
import Submission.FiniteFieldParameters10
import Submission.GeometricLower24

/-! A uniform coefficient certificate implies the full extremal lower bound. -/

namespace Erdos571

open Filter SimpleGraph MvPolynomial

open scoped Classical in
/-- Once a fixed nonzero coefficient certificate guarantees forbidden-graph
freeness over all sufficiently large finite fields, the random-algebraic
construction gives the extremal lower bound at every vertex size. -/
theorem extremal_lower_of_coefficient_certificate {W : Type*} (H : SimpleGraph W)
    (hH : ∀ w, ∃ z, H.Adj w z)
    (a b d : ℕ) (hb : 0 < b) (hab : a ≤ b) (hd : 1 ≤ d)
    (Q : MvPolynomial (Fin a × BoundedMonomial (Fin b ⊕ Fin b) d) (ZMod 2))
    (hQ : Q ≠ 0)
    (hfree : ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K],
      ∀ p : Fin a → restrictTotalDegree (Fin b ⊕ Fin b) K d,
      eval₂ (algebraMap (ZMod 2) K) (boundedMultiCoefficientEquiv (Fin a) d p) Q ≠ 0 →
        H.Free (algebraicGraph d p)) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  classical
  let N : ℕ := 2 * Q.totalDegree + 16
  have hfields : ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K],
      N ≤ Fintype.card K →
      ∃ G : SimpleGraph ((Fin b → K) ⊕ (Fin b → K)), H.Free G ∧
        (Fintype.card K : ℝ) ^ (2 * b - a) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    intro K _ _ _ hsize
    have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
    have hmean : algebraicMean (σ := Fin b) (τ := Fin b) (K := K) (κ := Fin a) =
        (Fintype.card K : ℝ) ^ (2 * b) / (Fintype.card K : ℝ) ^ a := by
      simp [algebraicMean, two_mul]
    have hsmall : (Q.totalDegree : ℝ) / Fintype.card K +
        4 / algebraicMean (σ := Fin b) (τ := Fin b) (K := K) (κ := Fin a) < 1 := by
      rw [hmean]
      apply Erdos571FiniteFieldParameters.certificate_plus_lower_tail_lt_one
      · exact_mod_cast (show 16 ≤ Fintype.card K by dsimp [N] at hsize; omega)
      · exact_mod_cast (show 2 * Q.totalDegree ≤ Fintype.card K by dsimp [N] at hsize; omega)
      · exact hb
      · exact hab
    obtain ⟨p, hp, he⟩ := exists_certificate_algebraicGraph (K := K) d hd Q hQ hsmall
    refine ⟨algebraicGraph d p, hfree K p hp, ?_⟩
    have hpow : (Fintype.card K : ℝ) ^ (2 * b - a) =
        algebraicMean (σ := Fin b) (τ := Fin b) (K := K) (κ := Fin a) := by
      rw [hmean, pow_sub₀ _ hq.ne' (by omega), div_eq_mul_inv]
    rw [hpow]
    linarith
  have hdyadic := Erdos571FiniteFieldParameters.dyadic_constructions_of_finite_fields
    H b (2 * b - a) N 2 hfields
  apply GeometricLower24.rpow_isBigO_extremal_of_constructions H hH
    2 a b (N + 1) (by norm_num) hb (by omega) 2 (by norm_num)
  intro k hk
  obtain ⟨G, hG, he⟩ := hdyadic k hk
  refine ⟨G, hG, ?_⟩
  simpa [Nat.cast_pow, pow_mul] using he

open scoped Classical in
/-- Rational-exponent form of the coefficient-certificate lower bound. -/
theorem rat_extremal_lower_of_coefficient_certificate {W : Type*} (H : SimpleGraph W)
    (hH : ∀ w, ∃ z, H.Adj w z)
    (a b d : ℕ) (hb : 0 < b) (hab : a ≤ b) (hd : 1 ≤ d)
    (Q : MvPolynomial (Fin a × BoundedMonomial (Fin b ⊕ Fin b) d) (ZMod 2))
    (hQ : Q ≠ 0)
    (hfree : ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K],
      ∀ p : Fin a → restrictTotalDegree (Fin b ⊕ Fin b) K d,
      eval₂ (algebraMap (ZMod 2) K) (boundedMultiCoefficientEquiv (Fin a) d p) Q ≠ 0 →
        H.Free (algebraicGraph d p)) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (n : ℝ) ^ ((2 - (a : ℚ) / b : ℚ) : ℝ))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  simpa using extremal_lower_of_coefficient_certificate H hH a b d hb hab hd Q hQ hfree

end Erdos571
