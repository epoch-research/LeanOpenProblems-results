import Submission.E126AnchorSelection
import Submission.E126Median

/-! The balanced projective-height annulus from the elementary anchor cutoff
and a finite metric median. No diagonal sum support is assumed. -/
namespace E126Architecture
open Finset

/-- Rational form of the balanced-subclique theorem. -/
theorem exists_balanced_height_annulus_rat {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℚ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (S : Finset ℕ) (hk : 1 ≤ S.card) (hn : 8 * S.card ≤ Fintype.card I)
    (hsupport : ∀ i j, i ≠ j → Interfaces.Supported S (Interfaces.ratioSum (a i / a j))) :
    ∃ B : Finset I, ∃ h : ℝ, 0 < h ∧ 3 * Fintype.card I ≤ 4 * B.card ∧
      (B.card : ℝ) ^ 2 * h / 12 ≤ (∑ i ∈ B, ∑ j ∈ B, Interfaces.pairF (a i) (a j)) / 2 ∧
      ∀ i ∈ B, ∀ j ∈ B,
        Interfaces.pairF (a i) (a j) ≤ ((100 * (S.card + 1) : ℕ) : ℝ) * h := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨t, ht⟩ := exists_finite_median (fun i j ↦ hdist (a i) (a j))
  obtain ⟨B, h, hh, hlog2, hB, hband⟩ :=
    exists_anchor_height_band a ha hinj S hk hn hsupport t
  refine ⟨B, h, hh, hB, ?_, ?_⟩
  · have hBreal : (3 : ℝ) * Fintype.card I ≤ 4 * B.card := by exact_mod_cast hB
    have hrow : ∀ i ∈ B, (B.card : ℝ) * h / 6 ≤
        ∑ j ∈ B, Interfaces.pairF (a i) (a j) := by
      intro i hi
      have hmed := median_subset (fun i j ↦ hdist (a i) (a j)) t i B (ht i)
        (fun y ↦ by
          simpa only [hdist_comm (a i) (a t)] using
            hdist_triangle (a i) (a t) (a y) (ha t).ne')
        (fun y ↦ by
          simpa only [hdist_comm (a y) (a i), add_comm] using
            hdist_triangle (a t) (a y) (a i) (ha y).ne')
      have hrowD : (B.card : ℝ) * h ≤ 3 * ∑ j ∈ B, hdist (a i) (a j) := by
        have hweight : 0 ≤ (4 : ℝ) * B.card - 3 * Fintype.card I := by linarith
        have hmul := mul_nonneg hweight (hdist_nonneg (a t) (a i))
        have hlow := mul_le_mul_of_nonneg_left (hband i hi).1 (Nat.cast_nonneg B.card : (0 : ℝ) ≤ _)
        nlinarith only [hmed, hmul, hlow]
      have hrowF : (1 / 2 : ℝ) * (∑ j ∈ B, hdist (a i) (a j)) ≤
          ∑ j ∈ B, Interfaces.pairF (a i) (a j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun j _ ↦ (pairF_bounds (ha i) (ha j)).1)
      nlinarith only [hrowD, hrowF]
    have hsum := Finset.sum_le_sum hrow
    have hsum' : (B.card : ℝ) * ((B.card : ℝ) * h / 6) ≤
        ∑ i ∈ B, ∑ j ∈ B, Interfaces.pairF (a i) (a j) := by
      simpa using hsum
    nlinarith only [hsum']
  · intro i hi j hj
    have hF := (pairF_bounds (ha i) (ha j)).2
    have htri := hdist_triangle (a i) (a t) (a j) (ha t).ne'
    rw [hdist_comm (a i) (a t)] at htri
    calc
      Interfaces.pairF (a i) (a j) ≤ (16 * (S.card : ℝ) + 9) * h := by
        nlinarith only [hF, htri, (hband i hi).2, (hband j hj).2, hlog2]
      _ ≤ ((100 * (S.card + 1) : ℕ) : ℝ) * h := by
        apply mul_le_mul_of_nonneg_right _ hh.le
        push_cast
        nlinarith [Nat.cast_nonneg S.card (α := ℝ)]

/-- Positive integral pair-sum cliques contain a balanced subclique of at least
three quarters of their vertices. The support set need not itself consist only
of primes; only its cardinality and the pair-sum support inclusions are used. -/
theorem exists_balanced_height_annulus {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (S : Finset ℕ) (hk : 1 ≤ S.card) (hn : 8 * S.card ≤ Fintype.card I)
    (hsupport : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S) :
    ∃ B : Finset I, ∃ h : ℝ, 0 < h ∧ 3 * Fintype.card I ≤ 4 * B.card ∧
      (B.card : ℝ) ^ 2 * h / 12 ≤ (∑ i ∈ B, ∑ j ∈ B, natPairF (a i) (a j)) / 2 ∧
      ∀ i ∈ B, ∀ j ∈ B,
        natPairF (a i) (a j) ≤ ((100 * (S.card + 1) : ℕ) : ℝ) * h := by
  apply exists_balanced_height_annulus_rat (fun i ↦ (a i : ℚ))
    (fun i ↦ by exact_mod_cast ha i) (fun i j he ↦ hinj (by simpa only [Nat.cast_inj] using he)) S hk hn
  intro i j hij
  refine ⟨(anchor_ratioSum_pos _).ne', ?_⟩
  exact (Nat.primeFactors_mono (natRatioSum_dvd_add (ha i) (ha j))
    (by have := ha i; omega)).trans (hsupport i j hij)

/-- The same export with the bundled `Supported` pair-sum hypothesis. -/
theorem exists_balanced_height_annulus_supported {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (S : Finset ℕ) (hk : 1 ≤ S.card) (hn : 8 * S.card ≤ Fintype.card I)
    (hsupport : ∀ i j, i ≠ j → Interfaces.Supported S (a i + a j)) :
    ∃ B : Finset I, ∃ h : ℝ, 0 < h ∧ 3 * Fintype.card I ≤ 4 * B.card ∧
      (B.card : ℝ) ^ 2 * h / 12 ≤ (∑ i ∈ B, ∑ j ∈ B, natPairF (a i) (a j)) / 2 ∧
      ∀ i ∈ B, ∀ j ∈ B,
        natPairF (a i) (a j) ≤ ((100 * (S.card + 1) : ℕ) : ℝ) * h :=
  exists_balanced_height_annulus a ha hinj S hk hn (fun i j hij ↦ (hsupport i j hij).2)

end E126Architecture
