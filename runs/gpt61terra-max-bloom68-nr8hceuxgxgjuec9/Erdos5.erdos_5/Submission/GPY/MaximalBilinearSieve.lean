import Submission.GPY.LogProductEncoding

/-!
# A maximal bilinear primitive-character large sieve

The exact logarithmic encoding of `mn ≤ y` converts the product cutoff into
one of the separable cyclic cutoffs handled by the finite Fourier maximal
large sieve.  The resulting bound is unconditional and has explicit
logarithmic losses from both the underlying large sieve and the cutoff
Fourier coefficients.  It holds uniformly over every endpoint `y ≤ Y` and
for arbitrary interval coefficients; no Vaughan or prime-distribution
assertion is used.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1500000

namespace GPY.MaximalBilinearSieve

open GPY.LogProductEncoding GPY.MaximalCutoffSieve GPY.BilinearLargeSieve

/-- The largest product of the two (possibly empty) shifted intervals is
bounded by this simple box parameter. -/
def productBox (L M A B : ℕ) : ℕ := (A + L) * (B + M)

/-- Bilinear character sum truncated by the actual product inequality. -/
noncomputable def productCutoffSum (q L M A B y : ℕ)
    (a : Fin L → ℂ) (b : Fin M → ℂ) (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact ∑ i : Fin L, ∑ j : Fin M,
    if (A + i.val) * (B + j.val) ≤ y then
      χ (((A + i.val) * (B + j.val) : ℕ) : ZMod q) * a i * b j
    else 0

/-- Every product in the interval box is at most `productBox`. -/
theorem product_le_box (L M A B : ℕ) (i : Fin L) (j : Fin M) :
    (A + i.val) * (B + j.val) ≤ productBox L M A B := by
  unfold productBox
  exact Nat.mul_le_mul (by have := i.isLt; omega) (by have := j.isLt; omega)

/-- Truncating at any endpoint above the box maximum is the same as
truncating at the box maximum. -/
theorem productCutoffSum_min_box (q L M A B y : ℕ)
    (a : Fin L → ℂ) (b : Fin M → ℂ) (χ : DirichletCharacter ℂ q) :
    productCutoffSum q L M A B y a b χ =
      productCutoffSum q L M A B (min y (productBox L M A B)) a b χ := by
  classical
  unfold productCutoffSum
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hb := product_le_box L M A B i j
  have hiff : (A + i.val) * (B + j.val) ≤ y ↔
      (A + i.val) * (B + j.val) ≤ min y (productBox L M A B) := by
    constructor
    · intro h
      exact le_min h hb
    · intro h
      exact h.trans (min_le_left _ _)
  simp only [hiff]

/-- The encoded cyclic cutoff is exactly the original product cutoff. -/
theorem productCutoffSum_eq_encoded (q L M A B y : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hy : y ≤ productBox L M A B)
    (a : Fin L → ℂ) (b : Fin M → ℂ) (χ : DirichletCharacter ℂ q) :
    productCutoffSum q L M A B y a b χ =
      cutoffSum (P := period (productBox L M A B)) q L M A B
        (logCutoff (productBox L M A B) y) a b
        (fun i => logLabel (productBox L M A B) (A + i.val))
        (fun j => logLabel (productBox L M A B) (B + j.val)) χ := by
  classical
  let Z := productBox L M A B
  letI : NeZero (period Z) := ⟨(period_pos Z).ne'⟩
  unfold productCutoffSum cutoffSum
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hm : 0 < A + i.val := by omega
  have hn : 0 < B + j.val := by omega
  have hprod : (A + i.val) * (B + j.val) ≤ Z := product_le_box L M A B i j
  have hlabel := logLabel_sum_lt_period Z (A + i.val) (B + j.val) hm hn hprod
  have hiff := product_le_iff_logCutoff Z (A + i.val) (B + j.val) y hm hn hy
  change (if (A + i.val) * (B + j.val) ≤ y then
      χ (((A + i.val) * (B + j.val) : ℕ) : ZMod q) * a i * b j else 0) =
    χ (((A + i.val) * (B + j.val) : ℕ) : ZMod q) * a i * b j *
      (if (logLabel Z (A + i.val) + logLabel Z (B + j.val)) % period Z < logCutoff Z y
        then 1 else 0)
  rw [Nat.mod_eq_of_lt hlabel]
  by_cases hp : (A + i.val) * (B + j.val) ≤ y
  · have hl := hiff.mp hp
    simp only [if_pos hp, if_pos hl, mul_one]
  · have hl : ¬ logLabel Z (A + i.val) + logLabel Z (B + j.val) < logCutoff Z y :=
      fun h => hp (hiff.mpr h)
    simp only [if_neg hp, if_neg hl, mul_zero]

/-- Maximum of the product-truncated bilinear sums over all endpoints up to
`Y`. -/
noncomputable def productCutoffMax (q L M A B Y : ℕ)
    (a : Fin L → ℂ) (b : Fin M → ℂ) (χ : DirichletCharacter ℂ q) : ℝ :=
  (Finset.Icc 0 Y).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
    (fun y => ‖productCutoffSum q L M A B y a b χ‖)

/-- The product-cutoff maximum is bounded by the cyclic-cutoff maximum,
independently of the endpoint `Y`. -/
theorem productCutoffMax_le_encoded (q L M A B Y : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (a : Fin L → ℂ) (b : Fin M → ℂ) (χ : DirichletCharacter ℂ q) :
    productCutoffMax q L M A B Y a b χ ≤
      cutoffMax (P := period (productBox L M A B)) q L M A B a b
        (fun i => logLabel (productBox L M A B) (A + i.val))
        (fun j => logLabel (productBox L M A B) (B + j.val)) χ := by
  let Z := productBox L M A B
  letI : NeZero (period Z) := ⟨(period_pos Z).ne'⟩
  unfold productCutoffMax
  apply Finset.sup'_le
  intro y hy
  rw [productCutoffSum_min_box]
  have hyZ : min y Z ≤ Z := min_le_right _ _
  rw [productCutoffSum_eq_encoded q L M A B (min y Z) hA hB hyZ]
  have hcut : logCutoff Z (min y Z) ≤ period Z := logCutoff_le_period Z (min y Z) hyZ
  unfold cutoffMax
  exact Finset.le_sup' (fun k => ‖cutoffSum (P := period Z) q L M A B k a b
    (fun i => logLabel Z (A + i.val)) (fun j => logLabel Z (B + j.val)) χ‖)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hcut⟩)

/-- **Maximal product-cutoff bilinear large sieve.** Both intervals must
start at a positive integer.  The maximum is uniform over every natural
endpoint `y ≤ Y`; the bound depends only logarithmically on the product box. -/
theorem maximal_bilinear_large_sieve (Q L M A B Y : ℕ) (hQ : 0 < Q)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (a : Fin L → ℂ) (b : Fin M → ℂ) :
    (∑ qc ∈ family Q, weight qc * productCutoffMax qc.1 L M A B Y a b qc.2) ≤
      (1 + 2 * (1 + Real.log (period (productBox L M A B) : ℝ))) *
        (Real.sqrt (sieveConstant Q L * (∑ i : Fin L, ‖a i‖ ^ 2)) *
          Real.sqrt (sieveConstant Q M * (∑ j : Fin M, ‖b j‖ ^ 2))) := by
  let Z := productBox L M A B
  letI : NeZero (period Z) := ⟨(period_pos Z).ne'⟩
  have hpoint (qc : Σ q : ℕ, DirichletCharacter ℂ q) :
      weight qc * productCutoffMax qc.1 L M A B Y a b qc.2 ≤
        weight qc * cutoffMax (P := period Z) qc.1 L M A B a b
          (fun i => logLabel Z (A + i.val)) (fun j => logLabel Z (B + j.val)) qc.2 := by
    apply mul_le_mul_of_nonneg_left (productCutoffMax_le_encoded qc.1 L M A B Y hA hB a b qc.2)
    unfold weight
    positivity
  calc
    _ ≤ ∑ qc ∈ family Q, weight qc * cutoffMax (P := period Z) qc.1 L M A B a b
        (fun i => logLabel Z (A + i.val)) (fun j => logLabel Z (B + j.val)) qc.2 :=
      Finset.sum_le_sum (fun qc hqc => hpoint qc)
    _ ≤ _ := maximal_cutoff_large_sieve Q L M A B hQ a b
      (fun i => logLabel Z (A + i.val)) (fun j => logLabel Z (B + j.val))

#print axioms productCutoffSum_min_box
#print axioms productCutoffSum_eq_encoded
#print axioms productCutoffMax_le_encoded
#print axioms maximal_bilinear_large_sieve

end GPY.MaximalBilinearSieve
