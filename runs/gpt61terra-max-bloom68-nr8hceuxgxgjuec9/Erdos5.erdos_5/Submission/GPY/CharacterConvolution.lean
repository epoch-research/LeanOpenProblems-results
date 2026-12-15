import Submission.GPY.HyperbolaIdentity
import Submission.GPY.MonotoneSummation
import Submission.GPY.VaughanCoefficients

/-!
# Type-I bounds for convolution character sums

These are finite, unconditional estimates.  They combine the exact
hyperbola identity with prefix bounds.  A support-restricted coefficient and
any uniform character-prefix estimate give a short Type-I bound; a trivial
length estimate gives a harmonic bound, including for the principal
character.
-/

open Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

set_option maxHeartbeats 1500000

namespace GPY.CharacterConvolution

open GPY.HyperbolaIdentity GPY.MonotoneSummation GPY.ScaleBounds
open GPY.VaughanIdentity GPY.VaughanCoefficients

/-- Character sum of a real arithmetic function over the positive integers. -/
noncomputable def characterSum (q Y : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 Y, (f n : ℂ) * χ (n : ZMod q)

/-- The logarithmic scale is monotone even at the exceptional value zero. -/
theorem logScale_mono : Monotone logScale := by
  intro m n hmn
  by_cases hm : m = 0
  · subst m
    dsimp [logScale]
    simp only [Nat.cast_zero, Real.log_zero]
    have hn := Real.log_natCast_nonneg n
    linarith
  · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    dsimp [logScale]
    linarith [Real.log_le_log hmpos hmn']

/-- A coefficient bounded in absolute value has a trivially bounded
character sum. -/
theorem characterSum_le_length (q Y : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) (D : ℝ) (hD : 0 ≤ D)
    (hf : ∀ n ∈ Finset.Icc 1 Y, |f n| ≤ D) :
    ‖characterSum q Y f χ‖ ≤ (Y : ℝ) * D := by
  unfold characterSum
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 Y, ‖(f n : ℂ) * χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 Y, D := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hχ := χ.norm_le_one (n : ZMod q)
      have hfn := hf n hn
      nlinarith [abs_nonneg (f n), norm_nonneg (χ (n : ZMod q))]
    _ = _ := by simp

/-- A short coefficient and a uniform prefix bound imply a short Type-I
bound.  The bound is uniform in the endpoint and does not require the
character to be primitive. -/
theorem convolution_le_short (q Y V : ℕ) (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hfsupp : ∀ d, V < d → f d = 0)
    (hf : ∀ d ∈ Finset.Icc 1 Y, |f d| ≤ C)
    (hg : ∀ n ≤ Y, ‖characterSum q n g χ‖ ≤ B) :
    ‖characterSum q Y (f * g) χ‖ ≤ (V : ℝ) * C * B := by
  classical
  unfold characterSum at ⊢
  rw [convolution_character_sum_prefix]
  let S := Finset.Icc 1 (min Y V)
  let F : ℕ → ℂ := fun d => (f d : ℂ) * χ (d : ZMod q) * characterSum q (Y / d) g χ
  have hsub : S ⊆ Finset.Icc 1 Y := Finset.Icc_subset_Icc_right (min_le_left _ _)
  have htruncate : (∑ d ∈ Finset.Icc 1 Y, F d) = ∑ d ∈ S, F d := by
    symm
    apply Finset.sum_subset hsub
    intro d hd hnot
    have hd' := Finset.mem_Icc.mp hd
    have hVd : V < d := by
      by_contra h
      apply hnot
      exact Finset.mem_Icc.mpr ⟨hd'.1, le_min hd'.2 (Nat.le_of_not_gt h)⟩
    simp [F, hfsupp d hVd]
  change ‖∑ d ∈ Finset.Icc 1 Y, F d‖ ≤ _
  rw [htruncate]
  calc
    _ ≤ ∑ d ∈ S, ‖F d‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ S, C * B := by
      apply Finset.sum_le_sum
      intro d hd
      have hfd := hf d (hsub hd)
      have hχ := χ.norm_le_one (d : ZMod q)
      have hg' := hg (Y / d) (Nat.div_le_self Y d)
      dsimp [F]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hfirst : |f d| * ‖χ (d : ZMod q)‖ ≤ C := by
        nlinarith [abs_nonneg (f d), norm_nonneg (χ (d : ZMod q))]
      exact (mul_le_mul hfirst hg' (norm_nonneg _) hC).trans (le_refl _)
    _ = (min Y V : ℝ) * (C * B) := by simp [S]
    _ ≤ (V : ℝ) * C * B := by
      have hmin : (min Y V : ℝ) ≤ V := by exact_mod_cast min_le_right Y V
      nlinarith [mul_nonneg hC hB]

/-- A trivial length estimate for the inner character prefix gives a
harmonic majorant for a Dirichlet convolution.  It is valid for every
character, including the principal one. -/
theorem convolution_le_harmonic (q Y : ℕ) (f g : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ d ∈ Finset.Icc 1 Y, |f d| ≤ C)
    (hg : ∀ n ≤ Y, ‖characterSum q n g χ‖ ≤ (n : ℝ) * D) :
    ‖characterSum q Y (f * g) χ‖ ≤ C * D * (Y : ℝ) * logScale Y := by
  classical
  unfold characterSum at ⊢
  rw [convolution_character_sum_prefix]
  let F : ℕ → ℂ := fun d => (f d : ℂ) * χ (d : ZMod q) * characterSum q (Y / d) g χ
  change ‖∑ d ∈ Finset.Icc 1 Y, F d‖ ≤ _
  have hpoint (d : ℕ) (hd : d ∈ Finset.Icc 1 Y) :
      ‖F d‖ ≤ (C * D * (Y : ℝ)) * (1 / (d : ℝ)) := by
    have hfd := hf d hd
    have hχ := χ.norm_le_one (d : ZMod q)
    have hg' := hg (Y / d) (Nat.div_le_self Y d)
    have hfirst : |f d| * ‖χ (d : ZMod q)‖ ≤ C := by
      nlinarith [abs_nonneg (f d), norm_nonneg (χ (d : ZMod q))]
    have hdiv : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) := Nat.cast_div_le
    have hprefix : ‖characterSum q (Y / d) g χ‖ ≤ ((Y : ℝ) / (d : ℝ)) * D :=
      hg'.trans (mul_le_mul_of_nonneg_right hdiv hD)
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ C * (((Y : ℝ) / (d : ℝ)) * D) :=
        mul_le_mul hfirst hprefix (norm_nonneg _) hC
      _ = _ := by ring
  have hharm : (∑ d ∈ Finset.Icc 1 Y, 1 / (d : ℝ)) = (harmonic Y : ℝ) := by
    simp [harmonic_eq_sum_Icc, one_div]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 Y, ‖F d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 Y, (C * D * (Y : ℝ)) * (1 / (d : ℝ)) :=
      Finset.sum_le_sum hpoint
    _ = (C * D * (Y : ℝ)) * (harmonic Y : ℝ) := by rw [← Finset.mul_sum, hharm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log Y) (by positivity)

#print axioms logScale_mono
#print axioms characterSum_le_length
#print axioms convolution_le_short
#print axioms convolution_le_harmonic

end GPY.CharacterConvolution
