import Submission.StarWindowFiniteKernelProbability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Prod

/-!
# Constructed finite independent sources

`piLaw` is the product of explicit probability vectors, not an independence
field. Factorization and splitting off one source are finite-sum theorems.
The latter allows arbitrary functions of all the OTHER sources: in particular,
nonlinear row failures may be multiplied by an independent selected center.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowFiniteKernel
open FiniteLaw
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- A finite product on the original source labels, including an empty family. -/
def piLaw (μ : ι → Distribution Ω) : Distribution (ι → Ω) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (μ i).nonneg (x i)
  total := by
    rw [← Fintype.prod_sum]
    simp only [Distribution.total, Finset.prod_const_one]

lemma expectation_pi_prod (μ : ι → Distribution Ω) (f : ι → Ω → ℝ) :
    (piLaw μ).expectation (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).expectation (f i) := by
  simp only [Distribution.expectation, piLaw, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : ι) (a : Ω) => (μ i).weight a * f i a)).symm

lemma expectation_pi_coordinate (μ : ι → Distribution Ω) (i : ι) (f : Ω → ℝ) :
    (piLaw μ).expectation (fun x => f (x i)) = (μ i).expectation f := by
  have h := expectation_pi_prod μ (fun j y => if j = i then f y else 1)
  simpa only [Finset.prod_ite_eq', Finset.mem_univ, if_true, expect_ite_const,
    expect_const] using h

/-- Insert the distinguished source value into a configuration of the others. -/
def insertSource (i : ι) (a : Ω) (z : {j : ι // j ≠ i} → Ω) : ι → Ω :=
  (Equiv.funSplitAt i Ω).symm (a, z)

@[simp] lemma insertSource_self (i : ι) (a : Ω) (z : {j : ι // j ≠ i} → Ω) :
    insertSource i a z i = a := by simp [insertSource, Equiv.funSplitAt_symm_apply]

@[simp] lemma insertSource_other (i : ι) (a : Ω) (z : {j : ι // j ≠ i} → Ω)
    (j : ι) (hj : j ≠ i) : insertSource i a z j = z ⟨j, hj⟩ := by
  simp [insertSource, Equiv.funSplitAt_symm_apply, hj]

lemma piLaw_weight_insert (μ : ι → Distribution Ω) (i : ι) (a : Ω)
    (z : {j : ι // j ≠ i} → Ω) :
    (piLaw μ).weight (insertSource i a z) =
      (μ i).weight a * (piLaw (fun j : {j : ι // j ≠ i} => μ j)).weight z := by
  change (∏ j, (μ j).weight (insertSource i a z j)) =
    (μ i).weight a * ∏ j : {j : ι // j ≠ i}, (μ j).weight (z j)
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => (μ j).weight (insertSource i a z j)) (Finset.mem_univ i)]
  rw [Finset.prod_subtype (p := fun j : ι => j ≠ i) (F := inferInstance) (Finset.univ.erase i) (by simp)]
  simp only [insertSource_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [insertSource_other i a z j j.property]

/-- Disintegration of a finite product into one source and all the others. -/
lemma expectation_pi_split (μ : ι → Distribution Ω) (i : ι) (f : (ι → Ω) → ℝ) :
    (piLaw μ).expectation f = (μ i).expectation (fun a =>
      (piLaw (fun j : {j : ι // j ≠ i} => μ j)).expectation (fun z => f (insertSource i a z))) := by
  unfold Distribution.expectation
  rw [← (Equiv.funSplitAt i Ω).symm.sum_comp
    (fun x => (piLaw μ).weight x * f x), Fintype.sum_prod_type]
  change (∑ a, ∑ z, (piLaw μ).weight (insertSource i a z) * f (insertSource i a z)) = _
  simp only [piLaw_weight_insert, mul_assoc, Finset.mul_sum]

/-- Independence of one coordinate from an arbitrary function of the others.
There is no independence assertion about several overlapping request rows. -/
lemma expectation_pi_independent (μ : ι → Distribution Ω) (i : ι) (f : Ω → ℝ)
    (g : (ι → Ω) → ℝ)
    (hg : ∀ a b z, g (insertSource i a z) = g (insertSource i b z)) :
    (piLaw μ).expectation (fun x => f (x i) * g x) =
      (μ i).expectation f * (piLaw μ).expectation g := by
  obtain ⟨a, _⟩ := (μ i).exists_pos
  rw [expectation_pi_split μ i, expectation_pi_split μ i g]
  simp only [insertSource_self]
  simp_rw [hg _ a]
  simp only [expect_mul, expect_const]
  simp only [Distribution.expectation, ← mul_assoc, ← Finset.sum_mul]

/-- Exact source marginals, including zero-weight outcomes. -/
lemma piLaw_prob_coordinate (μ : ι → Distribution Ω) (i : ι) (P : Ω → Prop) :
    (piLaw μ).prob (fun x => P (x i)) = (μ i).prob P := by
  rw [Distribution.prob_eq_expectation, Distribution.prob_eq_expectation]
  exact expectation_pi_coordinate μ i (fun a => if P a then 1 else 0)

end StarWindowFiniteKernel
