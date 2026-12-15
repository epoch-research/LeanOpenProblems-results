import Submission.AuxDef
import Submission.PrEstMert
import Submission.ProdSieveSquare

/-!
# Upper product weights at a fixed power level

Index the multilinear square by squarefree integers and divide by the square
of its unsquared value on clean inputs. In terms of the retained mass `H`,
this gives a majorant with formal mean `∏ q, (1 - g q) / H` (the division is
outside the product). The slightly enlarged level takes care of the size of
these normalized coefficients as well as their support.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Finset Filter

namespace ProdSieve

variable {z D K : ℕ} {g : ℕ → ℝ}

/-- Different subsets of primes give different integers in `(0,D]`. -/
private lemma small_card (P : Finset ℕ) (D : ℕ) (hp : ∀ q ∈ P, Nat.Prime q) :
    (small P D).card ≤ D := by
  have inv {S : Finset ℕ} (hs : S ∈ small P D) : (∏ q ∈ S, q).primeFactors = S :=
    Nat.primeFactors_prod fun q hq ↦ hp q ((mem_small.mp hs).1 hq)
  calc
    _ ≤ (Ioc 0 D).card := by
      refine card_le_card_of_injOn (fun S ↦ ∏ q ∈ S, q) ?_ ?_
      · intro S hs
        obtain ⟨hs₁, hs₂⟩ := mem_small.mp hs
        exact mem_Ioc.mpr ⟨prod_pos fun q hq ↦ (hp q (hs₁ hq)).pos, hs₂⟩
      · intro S hs T ht he
        exact (inv hs).symm.trans ((congrArg Nat.primeFactors he).trans (inv ht))
    _ = _ := by simp

private lemma mono_subset {d : ℕ} (hd : d ∈ monoSet z K) :
    d.primeFactors ⊆ Nat.primesBelow z := fun q hq ↦
  Nat.mem_primesBelow.mpr ⟨(mem_filter.mp hd).2.2 q hq, Nat.prime_of_mem_primeFactors hq⟩

private lemma prod_mem {U : Finset ℕ} (hU : U ⊆ Nat.primesBelow z)
    (hu : (∏ q ∈ U, q) ≤ z ^ K) : (∏ q ∈ U, q) ∈ monoSet z K := by
  have hp : ∀ q ∈ U, Nat.Prime q := fun _ hq ↦ (Nat.mem_primesBelow.mp (hU hq)).2
  have hsf : Squarefree (∏ q ∈ U, q) := by
    refine squarefree_prod_of_pairwise_isCoprime (fun p hp' q hq' hne ↦ ?_)
      (fun q hq ↦ (hp q hq).prime.squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p hp') (hp q hq')).mpr hne)
  rw [monoSet, mem_filter, mem_seg, Nat.primeFactors_prod hp]
  exact ⟨⟨prod_pos fun q hq ↦ (hp q hq).pos, by exact_mod_cast hu⟩, hsf,
    fun _ hq ↦ (Nat.mem_primesBelow.mp (hU hq)).1⟩

private def weight (z D : ℕ) (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  squareCoeff (Nat.primesBelow z) D g d.primeFactors / retained (Nat.primesBelow z) D g ^ 2

/-- Reindex any test of the coefficients. Terms outside the image of
`monoSet` necessarily have coefficient zero. -/
private lemma sum_weight (hcut : D ^ 2 ≤ z ^ K) (g : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    (∑ d ∈ monoSet z K, weight z D g d * f d.primeFactors) =
      (∑ U ∈ (Nat.primesBelow z).powerset, squareCoeff (Nat.primesBelow z) D g U * f U) /
        retained (Nat.primesBelow z) D g ^ 2 := by
  simp only [weight, div_mul_eq_mul_div, sum_div]
  refine sum_of_injOn Nat.primeFactors ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro d hd e he h
    have inv {n : ℕ} (hn : n ∈ monoSet z K) : (∏ q ∈ n.primeFactors, q) = n :=
      Nat.prod_primeFactors_of_squarefree (mem_filter.mp hn).2.1
    exact (inv hd).symm.trans ((congrArg (fun U : Finset ℕ ↦ ∏ q ∈ U, q) h).trans (inv he))
  · exact fun _ hd ↦ mem_powerset.mpr (mono_subset hd)
  · intro U hU hn
    have hz : squareCoeff (Nat.primesBelow z) D g U = 0 := by
      by_contra hc
      have hu := mem_powerset.mp hU
      have hl := (square_support (fun _ hq ↦ (Nat.mem_primesBelow.mp hq).2) hc).trans hcut
      exact hn ⟨∏ q ∈ U, q, prod_mem hu hl,
        Nat.primeFactors_prod (fun _ hq ↦ (Nat.mem_primesBelow.mp (hu hq)).2)⟩
    rw [hz, zero_mul, zero_div]

private lemma weight_bound (hsize : 4 * (D : ℝ) ^ 2 ≤ (z : ℝ) ^ K)
    (hg : ∀ q ∈ Nat.primesBelow z, 0 ≤ g q ∧ g q ≤ 1)
    (hr : 0.9999 ≤ retained (Nat.primesBelow z) D g) {d : ℕ} (hd : d ∈ monoSet z K) :
    |weight z D g d| ≤ (z : ℝ) ^ K := by
  have hpos : 0 < retained (Nat.primesBelow z) D g := by linarith
  have hh : 1 ≤ 4 * retained (Nat.primesBelow z) D g ^ 2 := by nlinarith only [hr]
  rw [weight, abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos hpos)]
  calc
    _ ≤ ((small (Nat.primesBelow z) D).card : ℝ) ^ 2 := square_bound (mono_subset hd) hg D
    _ ≤ (D : ℝ) ^ 2 := by
      exact (sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
        (Nat.cast_le.mpr (small_card _ _ fun _ hq ↦ (Nat.mem_primesBelow.mp hq).2))
    _ ≤ (D : ℝ) ^ 2 * (4 * retained (Nat.primesBelow z) D g ^ 2) :=
      le_mul_of_one_le_right (sq_nonneg _) hh
    _ = 4 * (D : ℝ) ^ 2 * retained (Nat.primesBelow z) D g ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize (sq_nonneg _)

end ProdSieve

open ProdSieve

/-- Upper sieve for all admissible local densities, with a single absolute
power level. The cutoff before squaring is `z^40000`. -/
theorem upper_prod : UpperProd := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 40000 ≤ (k : ℝ) := ⟨40000, by norm_num⟩
  refine ⟨k * 2 + 2, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_log_bound mert] with z hz hm g hg
  let D := z ^ k
  have hcut : D ^ 2 ≤ z ^ (k * 2 + 2) := by
    unfold D
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  have hsize : 4 * (D : ℝ) ^ 2 ≤ (z : ℝ) ^ (k * 2 + 2) := by
    unfold D
    rw [pow_add, pow_mul, mul_comm, Nat.cast_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [show (2 : ℝ) ≤ z by exact_mod_cast hz]
  have hu : ∀ q ∈ Nat.primesBelow z, 0 ≤ g q ∧ g q ≤ 1 := fun q hq ↦
    ⟨(hg q hq).1, ProdSieve.le_one (Nat.mem_primesBelow.mp hq).2 (hg q hq).2⟩
  have hr : 0.9999 ≤ retained (Nat.primesBelow z) D g := retained_lower hz hk hg (hm g hg)
  have hpos : 0 < retained (Nat.primesBelow z) D g := by linarith
  refine ⟨weight z D g, fun _ hd ↦ weight_bound hsize hu hr hd, ?_, ?_⟩
  · intro A
    rw [sum_weight hcut g (fun U ↦ if U ⊆ A then 1 else 0), le_div_iff₀ (sq_pos_of_pos hpos)]
    simpa only [ite_mul, one_mul, zero_mul] using square_majorant (Nat.primesBelow z) D g A
  · rw [sum_weight hcut g (fun U ↦ ∏ q ∈ U, g q), square_mean, sq,
      mul_div_mul_left _ _ hpos.ne', div_le_iff₀ hpos]
    have hn : 0 ≤ ∏ q ∈ Nat.primesBelow z, (1 - g q) :=
      prod_nonneg fun q hq ↦ sub_nonneg.mpr (hu q hq).2
    have hb : 1 ≤ 1.001 * retained (Nat.primesBelow z) D g := by linarith
    simpa only [one_mul, mul_right_comm] using mul_le_mul_of_nonneg_right hb hn

end E970
