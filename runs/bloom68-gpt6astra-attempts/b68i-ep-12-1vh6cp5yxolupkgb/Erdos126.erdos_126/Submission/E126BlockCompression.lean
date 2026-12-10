import Submission.E126FiniteGram

/-! The complete analytic aggregation of signed block tests, conditional only on capture. -/
namespace E126Architecture
open Finset

variable {I P B : Type*} [Fintype I] [Fintype P] [Fintype B] [DecidableEq B]

noncomputable def blockTest (block : I → B) (X : I → I → ℝ) (σ : I → ℝ) (b : B) : ℝ :=
  let s := Finset.univ.filter (fun i ↦ block i = b)
  (∑ i ∈ s, ∑ j ∈ s, σ i * σ j * X i j) / (s.card : ℝ)

lemma block_tests_sq_le (block : I → B) (X : I → I → ℝ) (σ : I → ℝ)
    (hσ : ∀ i, σ i ^ 2 = 1) :
    (∑ b, blockTest block X σ b ^ 2) ≤ energy X := by
  calc
    _ ≤ ∑ b, ∑ i ∈ Finset.univ.filter (fun i ↦ block i = b),
      ∑ j ∈ Finset.univ.filter (fun j ↦ block j = b), X i j ^ 2 := by
      apply Finset.sum_le_sum
      intro b hb
      exact normalized_block_test_sq _ X σ (fun i _ ↦ hσ i)
    _ ≤ energy X := block_energies_le block X

/-- The missing input is combinatorial capture, not a rank or spectral assertion. -/
theorem compression_from_block_tests (X : P → I → I → ℝ) (block : P → I → B)
    (σ : P → I → ℝ) (hσ : ∀ p i, σ p i ^ 2 = 1)
    (hcross : ∀ p q, 0 ≤ frob (X p) (X q))
    (L : ℝ) (hL : 0 ≤ L)
    (hcapture : L / 2 ≤ ∑ p, ∑ b, blockTest (block p) (X p) (σ p) b) :
    L^2 ≤ 4 * (Fintype.card P : ℝ) * (Fintype.card B : ℝ) *
      energy (fun i j ↦ ∑ p, X p i j) := by
  let T : ℝ := ∑ p, ∑ b, blockTest (block p) (X p) (σ p) b
  have hT : L ≤ 2 * T := by dsimp [T]; linarith
  have hT0 : 0 ≤ 2 * T := le_trans hL hT
  have hL2 : L^2 ≤ 4 * T^2 := by nlinarith [(sq_le_sq₀ hL hT0).mpr hT]
  have hc := sum_sq_le_card_mul (Finset.univ : Finset (P × B))
    (fun pb ↦ blockTest (block pb.1) (X pb.1) (σ pb.1) pb.2)
  have hc' : T^2 ≤ ((Fintype.card P : ℝ) * (Fintype.card B : ℝ)) *
      (∑ p, ∑ b, blockTest (block p) (X p) (σ p) b ^ 2) := by
    simpa [T, Fintype.sum_prod_type] using hc
  have he : (∑ p, ∑ b, blockTest (block p) (X p) (σ p) b ^ 2) ≤
      energy (fun i j ↦ ∑ p, X p i j) := by
    calc
      _ ≤ ∑ p, energy (X p) := Finset.sum_le_sum (fun p _ ↦ block_tests_sq_le _ _ _ (hσ p))
      _ ≤ _ := sum_energy_le_energy_sum X hcross
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (Fintype.card P : ℝ) * (Fintype.card B : ℝ) by positivity)
  nlinarith only [hL2, hc', hm]

end E126Architecture
