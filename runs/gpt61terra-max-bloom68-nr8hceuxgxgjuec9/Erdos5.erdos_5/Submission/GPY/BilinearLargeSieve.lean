import Submission.GPY.ShiftedCharacterLargeSieve

/-!
# A bilinear consequence of the primitive-character large sieve

For two arbitrary coefficient vectors supported on arbitrary intervals, a
weighted Cauchy–Schwarz argument gives the standard unrestricted bilinear
large-sieve bound (with the logarithmic loss from our additive sieve).  This
is the factorized part of a Vaughan Type-II estimate; it does not yet control
an `mn ≤ y` cutoff or a maximum over `y`.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1000000

namespace GPY.BilinearLargeSieve

open GPY.PrimitiveCharacter GPY.ShiftedCharacterLargeSieve

/-- Finite weighted Cauchy–Schwarz in squared form. -/
theorem weighted_cauchy_sq {ι : Type*} (s : Finset ι)
    (w f g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i * g i) ^ 2 ≤
      (∑ i ∈ s, w i * f i ^ 2) * (∑ i ∈ s, w i * g i ^ 2) := by
  let F : ι → ℝ := fun i => Real.sqrt (w i) * f i
  let G : ι → ℝ := fun i => Real.sqrt (w i) * g i
  have hfg : (∑ i ∈ s, F i * G i) = ∑ i ∈ s, w i * f i * g i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [F, G]
    calc
      _ = (Real.sqrt (w i) * Real.sqrt (w i)) * f i * g i := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hw i hi)]
  have hf : (∑ i ∈ s, F i ^ 2) = ∑ i ∈ s, w i * f i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [F]
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hg : (∑ i ∈ s, G i ^ 2) = ∑ i ∈ s, w i * g i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [G]
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq s F G
  rwa [hfg, hf, hg] at h

/-- Primitive characters with modulus at most `Q`, as a dependent finite
family. -/
noncomputable def family (Q : ℕ) : Finset (Σ q : ℕ, DirichletCharacter ℂ q) :=
  (Finset.Icc 1 Q).sigma primitiveSet

noncomputable def weight (qc : Σ q : ℕ, DirichletCharacter ℂ q) : ℝ :=
  (qc.1 : ℝ) / (qc.1.totient : ℝ)

noncomputable def sieveConstant (Q L : ℕ) : ℝ :=
  (L : ℝ) + 4 * ((Q ^ 2 : ℕ) : ℝ) * (1 + Real.log ((Q ^ 2 : ℕ) : ℝ))

theorem sieveConstant_nonneg (Q L : ℕ) : 0 ≤ sieveConstant Q L := by
  have hlog := Real.log_natCast_nonneg (Q ^ 2)
  unfold sieveConstant
  positivity

/-- Unrestricted product of two interval sums, written as a genuine bilinear
character sum. -/
noncomputable def bilinearSum (q L M A B : ℕ) (a : Fin L → ℂ) (b : Fin M → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ i : Fin L, ∑ j : Fin M,
    χ (((A + i.val) * (B + j.val) : ℕ) : ZMod q) * a i * b j

theorem bilinearSum_factor (q L M A B : ℕ) (a : Fin L → ℂ) (b : Fin M → ℂ)
    (χ : DirichletCharacter ℂ q) :
    bilinearSum q L M A B a b χ =
      shiftedCharacterSum q L A a χ * shiftedCharacterSum q M B b χ := by
  unfold bilinearSum shiftedCharacterSum
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.cast_mul, map_mul]
  ring

/-- A bilinear large-sieve bound in squared form.  There is deliberately no
`mn ≤ y` truncation or maximum in this theorem. -/
theorem bilinear_large_sieve_sq (Q L M A B : ℕ) (hQ : 0 < Q)
    (a : Fin L → ℂ) (b : Fin M → ℂ) :
    (∑ qc ∈ family Q, weight qc * ‖bilinearSum qc.1 L M A B a b qc.2‖) ^ 2 ≤
      (sieveConstant Q L * (∑ i : Fin L, ‖a i‖ ^ 2)) *
        (sieveConstant Q M * (∑ j : Fin M, ‖b j‖ ^ 2)) := by
  classical
  let f : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ := fun qc =>
    ‖shiftedCharacterSum qc.1 L A a qc.2‖
  let g : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ := fun qc =>
    ‖shiftedCharacterSum qc.1 M B b qc.2‖
  have hw : ∀ qc ∈ family Q, 0 ≤ weight qc := by
    intro qc hqc
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hleft : (∑ qc ∈ family Q, weight qc * ‖bilinearSum qc.1 L M A B a b qc.2‖) =
      ∑ qc ∈ family Q, weight qc * f qc * g qc := by
    apply Finset.sum_congr rfl
    intro qc hqc
    rw [bilinearSum_factor, norm_mul]
    dsimp [f, g]
    ring
  have hf : (∑ qc ∈ family Q, weight qc * f qc ^ 2) ≤
      sieveConstant Q L * (∑ i : Fin L, ‖a i‖ ^ 2) := by
    unfold family
    rw [Finset.sum_sigma]
    dsimp only [weight, f]
    simp_rw [← Finset.mul_sum]
    change (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) * shiftedEnergy q L A a) ≤ _
    exact shifted_primitive_character_large_sieve Q L A hQ a
  have hg : (∑ qc ∈ family Q, weight qc * g qc ^ 2) ≤
      sieveConstant Q M * (∑ j : Fin M, ‖b j‖ ^ 2) := by
    unfold family
    rw [Finset.sum_sigma]
    dsimp only [weight, g]
    simp_rw [← Finset.mul_sum]
    change (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) * shiftedEnergy q M B b) ≤ _
    exact shifted_primitive_character_large_sieve Q M B hQ b
  have hg0 : 0 ≤ ∑ qc ∈ family Q, weight qc * g qc ^ 2 := by
    exact Finset.sum_nonneg (fun qc hqc => mul_nonneg (hw qc hqc) (sq_nonneg _))
  have hfbound0 : 0 ≤ sieveConstant Q L * (∑ i : Fin L, ‖a i‖ ^ 2) := by
    exact mul_nonneg (sieveConstant_nonneg Q L) (Finset.sum_nonneg (fun i hi => sq_nonneg _))
  rw [hleft]
  exact (weighted_cauchy_sq (family Q) weight f g hw).trans (mul_le_mul hf hg hg0 hfbound0)

/-- The corresponding unsquared form, with nonnegative square roots. -/
theorem bilinear_large_sieve (Q L M A B : ℕ) (hQ : 0 < Q)
    (a : Fin L → ℂ) (b : Fin M → ℂ) :
    (∑ qc ∈ family Q, weight qc * ‖bilinearSum qc.1 L M A B a b qc.2‖) ≤
      Real.sqrt (sieveConstant Q L * (∑ i : Fin L, ‖a i‖ ^ 2)) *
        Real.sqrt (sieveConstant Q M * (∑ j : Fin M, ‖b j‖ ^ 2)) := by
  have h := Real.sqrt_le_sqrt (bilinear_large_sieve_sq Q L M A B hQ a b)
  have hleft : 0 ≤ ∑ qc ∈ family Q, weight qc * ‖bilinearSum qc.1 L M A B a b qc.2‖ := by
    apply Finset.sum_nonneg
    intro qc hqc
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _)
  have hfirst : 0 ≤ sieveConstant Q L * (∑ i : Fin L, ‖a i‖ ^ 2) :=
    mul_nonneg (sieveConstant_nonneg Q L) (Finset.sum_nonneg (fun i hi => sq_nonneg _))
  rw [Real.sqrt_sq hleft, Real.sqrt_mul hfirst] at h
  exact h

#print axioms weighted_cauchy_sq
#print axioms bilinearSum_factor
#print axioms bilinear_large_sieve_sq
#print axioms bilinear_large_sieve

end GPY.BilinearLargeSieve
