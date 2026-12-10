import Submission.HeavyParameters29

/-! Fixed target-only vertex and path budgets for local heavy forcing. -/

namespace Erdos571.HeavyBudgets29

/-- Each alternating pool needs at most this many vertices, independently of
which short heavy length is being used. -/
def poolSize (p q ell : ℕ) : ℕ := p + q + 2 + ell * p * q

/-- The original pool also reserves two distinct roots for the two extractions. -/
def seedSize (p q ell : ℕ) : ℕ := poolSize p q ell + 2

/-- All vertices excluded during either of the two extractions. -/
def forbiddenSize (p q ell : ℕ) : ℕ := 2 * poolSize p q ell + 4

/-- A uniform majorant of the final link-selection budget. -/
def linkBudget (p q ell : ℕ) : ℕ := p + q + 2 + (p * q) * (3 * ell + 2)

lemma seedSize_ge_two (p q ell : ℕ) : 2 ≤ seedSize p q ell := by
  simp only [seedSize]
  omega

lemma quotient_le_length {m j r ell : ℕ} (hj : 0 < j) (heq : m * j + r = ell) :
    m ≤ ell := by nlinarith

lemma poolSize_ge_junctions (p q : ℕ) {m j r ell : ℕ}
    (hj : 0 < j) (heq : m * j + r = ell) :
    p + (p * q) * m ≤ poolSize p q ell := by
  have hm := quotient_le_length hj heq
  unfold poolSize
  calc
    p + (p * q) * m ≤ p + (p * q) * ell := Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) p
    _ = p + ell * p * q := by ring
    _ ≤ p + q + 2 + ell * p * q := by omega

lemma poolSize_ge_reservoir_budget (p q : ℕ) {m j r ell : ℕ}
    (hm : 0 < m) (hj : 0 < j) (heq : m * j + r = ell) :
    (p * q) * (m - 1) + (p + q + 2 + (p * q) * (r + 1)) ≤
      poolSize p q ell := by
  have hmr : m + r ≤ ell := by nlinarith
  have hm' : m - 1 + 1 = m := by omega
  calc
    (p * q) * (m - 1) + (p + q + 2 + (p * q) * (r + 1)) =
        p + q + 2 + (p * q) * (m + r) := by
      conv_rhs => rw [← hm']
      ring
    _ ≤ p + q + 2 + (p * q) * ell := Nat.add_le_add_left (Nat.mul_le_mul_left _ hmr) _
    _ = poolSize p q ell := by unfold poolSize; ring

lemma link_budget_le (p q : ℕ) {m j r ell : ℕ}
    (hj : 0 < j) (heq : m * j + r = ell) :
    p + q + 2 + (p * q) * (m + 1) + (p * q) * (r + 1) +
      ((p * q) * m) * (j + 1) ≤ linkBudget p q ell := by
  have hm := quotient_le_length hj heq
  have hform : p + q + 2 + (p * q) * (m + 1) + (p * q) * (r + 1) +
      ((p * q) * m) * (j + 1) = p + q + 2 + (p * q) * (ell + 2 * m + 2) := by
    rw [← heq]
    ring
  rw [hform]
  unfold linkBudget
  gcongr
  omega

lemma forbiddenSize_ge_extractions (p q ell : ℕ) :
    seedSize p q ell + poolSize p q ell + 2 ≤ forbiddenSize p q ell := by
  simp only [seedSize, forbiddenSize]
  omega

/-- One multiplicity and degree cutoff suffice for the initial star, the
residual broom (including residual zero), and every final avoiding link. -/
theorem exists_forcing_parameters (p q ell : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ M D₀ : ℕ,
      linkBudget p q ell < M ∧ forbiddenSize p q ell < M ∧ 0 < D₀ ∧
      ∀ {V : Type*} [DecidableEq V] (D k : ℕ) (B Z : Finset V),
        D₀ ≤ D → Z.card ≤ forbiddenSize p q ell → 1 ≤ k →
        η * (D : ℝ) ^ k ≤ (B.card : ℝ) →
        HeavyParameters29.extractionCoefficient p q ell (poolSize p q ell) * D ^ k <
          (M - Z.card) * (B \ Z).card :=
  HeavyParameters29.exists_parameters_finset η hη
    (HeavyParameters29.extractionCoefficient p q ell (poolSize p q ell))
    (forbiddenSize p q ell) (linkBudget p q ell)

end Erdos571.HeavyBudgets29
