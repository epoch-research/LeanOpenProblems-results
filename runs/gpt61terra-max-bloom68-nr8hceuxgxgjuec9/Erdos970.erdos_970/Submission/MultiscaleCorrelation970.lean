import Submission.MultiscalePoint970

/-!
# Correlation and discrepancy for finitely many disjoint prime blocks

A product of arbitrary bounded block-sieve sums has the expected Euler main
term and a discrepancy at most the product of the numbers of terms.
-/

open Finset
open scoped BigOperators
open Erdos970Kanold Erdos970Quasi

namespace Erdos970Multiscale

lemma count_dvd_discrepancy_real (a N d : ℕ) (hd : 0 < d) :
    |(((Ico a (a+N)).filter (fun x ↦ d ∣ x)).card : ℝ) - (N : ℝ) / d| < 1 := by
  have h := count_dvd_discrepancy a N d hd
  have h' : (((|(((Ico a (a+N)).filter (fun x ↦ d ∣ x)).card : ℚ) -
      (N : ℚ) / d| : ℚ) : ℝ)) < 1 := by exact_mod_cast h
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast] using h'

/-- Product of block indicators equals the indicator for their prime union. -/
lemma product_dvd_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) (hprime : ∀ i p, p ∈ S i → p.Prime) (x : ℕ) :
    (∏ i, (if subproduct (S i) ∣ x then (1 : ℝ) else 0)) =
      if subproduct (Finset.univ.biUnion S) ∣ x then 1 else 0 := by
  classical
  have hU : ∀ p ∈ Finset.univ.biUnion S, p.Prime := by
    intro p hp
    obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
    exact hprime i p hp
  have heq : subproduct (Finset.univ.biUnion S) ∣ x ↔
      ∀ i, subproduct (S i) ∣ x := by
    rw [subproduct_dvd_iff hU x]
    constructor
    · intro hall i
      apply (subproduct_dvd_iff (hprime i) x).mpr
      intro p hp
      exact hall p (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)
    · intro hall p hp
      obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
      exact (subproduct_dvd_iff (hprime i) x).mp (hall i) p hp
  by_cases h : ∀ i, subproduct (S i) ∣ x
  · simp only [if_pos (heq.mpr h)]
    apply Finset.prod_eq_one
    intro i hi
    simp [h i]
  · have hu : ¬ subproduct (Finset.univ.biUnion S) ∣ x := fun hd ↦ h (heq.mp hd)
    simp only [if_neg hu]
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- Multiplicativity of the prime product over disjoint blocks. -/
lemma subproduct_biUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    subproduct (Finset.univ.biUnion S) = ∏ i, subproduct (S i) := by
  unfold subproduct
  apply Finset.prod_biUnion
  intro i hi j hj hij
  exact hdisj hij

noncomputable def correlationPoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → Finset (Finset ℕ)) (f : ι → Finset ℕ → ℝ) (x : ℕ) : ℝ :=
  ∏ i, ∑ S ∈ T i, f i S * (if subproduct S ∣ x then 1 else 0)

noncomputable def correlationDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → Finset (Finset ℕ)) (f : ι → Finset ℕ → ℝ) : ℝ :=
  ∏ i, ∑ S ∈ T i, f i S * ((subproduct S : ℝ)⁻¹)

/-- General product-sieve correlation, with one unit of discrepancy per
choice of one subset from every block. -/
theorem correlation_discrepancy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (hprime : ∀ i p, p ∈ blocks i → p.Prime)
    (hdisj : Pairwise (fun i j ↦ Disjoint (blocks i) (blocks j)))
    (T : ι → Finset (Finset ℕ)) (hT : ∀ i S, S ∈ T i → S ⊆ blocks i)
    (f : ι → Finset ℕ → ℝ) (hf : ∀ i S, S ∈ T i → |f i S| ≤ 1)
    (a N : ℕ) :
    |(∑ x ∈ Ico a (a+N), correlationPoint T f x) -
       (N : ℝ) * correlationDensity T f| ≤
       ((Fintype.piFinset T).card : ℝ) := by
  classical
  let U := Fintype.piFinset T
  let coeff : (ι → Finset ℕ) → ℝ := fun S ↦ ∏ i, f i (S i)
  let d : (ι → Finset ℕ) → ℕ := fun S ↦ subproduct (Finset.univ.biUnion S)
  have hsprime (S : ι → Finset ℕ) (hS : S ∈ U) : ∀ i p, p ∈ S i → p.Prime := by
    intro i p hp
    have hSi : S i ∈ T i := Fintype.mem_piFinset.mp hS i
    exact hprime i p (hT i (S i) hSi hp)
  have hsdisj (S : ι → Finset ℕ) (hS : S ∈ U) :
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    intro i j hij
    have hi := hT i (S i) (Fintype.mem_piFinset.mp hS i)
    have hj := hT j (S j) (Fintype.mem_piFinset.mp hS j)
    exact Disjoint.mono hi hj (hdisj hij)
  have hdpos (S : ι → Finset ℕ) (hS : S ∈ U) : 0 < d S := by
    apply subproduct_pos
    intro p hp
    obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
    exact hsprime S hS i p hp
  have hcabs (S : ι → Finset ℕ) (hS : S ∈ U) : |coeff S| ≤ 1 := by
    unfold coeff
    rw [Finset.abs_prod]
    apply Finset.prod_le_one
    · intro i hi
      exact abs_nonneg _
    · intro i hi
      exact hf i (S i) (Fintype.mem_piFinset.mp hS i)
  have hactual : (∑ x ∈ Ico a (a+N), correlationPoint T f x) =
      ∑ S ∈ U, coeff S * (((Ico a (a+N)).filter (fun x ↦ d S ∣ x)).card : ℝ) := by
    simp only [correlationPoint, Finset.prod_univ_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S hS
    have hS' : S ∈ U := hS
    calc
      _ = ∑ x ∈ Ico a (a+N), coeff S * (if d S ∣ x then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.prod_mul_distrib, product_dvd_indicator S (hsprime S hS') x]
      _ = _ := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdens : (N : ℝ) * correlationDensity T f =
      ∑ S ∈ U, coeff S * ((N : ℝ) / d S) := by
    unfold correlationDensity
    rw [Finset.prod_univ_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hprod := subproduct_biUnion S (hsdisj S hS)
    have hdiv : (∏ i, ((subproduct (S i) : ℕ) : ℝ)⁻¹) = ((d S : ℕ) : ℝ)⁻¹ := by
      rw [Finset.prod_inv_distrib]
      congr 1
      change (∏ i, ((subproduct (S i) : ℕ) : ℝ)) = ((subproduct (Finset.univ.biUnion S) : ℕ) : ℝ)
      rw [hprod, Nat.cast_prod]
    rw [Finset.prod_mul_distrib, hdiv]
    simp only [div_eq_mul_inv]
    dsimp [coeff]
    ring
  have heq : (∑ x ∈ Ico a (a+N), correlationPoint T f x) -
      (N : ℝ) * correlationDensity T f =
      ∑ S ∈ U, coeff S *
        ((((Ico a (a+N)).filter (fun x ↦ d S ∣ x)).card : ℝ) - (N : ℝ) / d S) := by
    rw [hactual, hdens, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    ring
  rw [heq]
  calc
    |∑ S ∈ U, coeff S *
        ((((Ico a (a+N)).filter (fun x ↦ d S ∣ x)).card : ℝ) - (N : ℝ) / d S)| ≤
      ∑ S ∈ U, |coeff S *
        ((((Ico a (a+N)).filter (fun x ↦ d S ∣ x)).card : ℝ) - (N : ℝ) / d S)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ U, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro S hS
      rw [abs_mul]
      exact mul_le_one₀ (hcabs S hS) (abs_nonneg _)
        (le_of_lt (count_dvd_discrepancy_real a N (d S) (hdpos S hS)))
    _ = (U.card : ℝ) := by simp

end Erdos970Multiscale
