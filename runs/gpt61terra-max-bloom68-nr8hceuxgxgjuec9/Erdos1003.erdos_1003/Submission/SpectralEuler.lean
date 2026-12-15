import Submission.SpectralRatHeight
import Submission.SpectralOddComplexity

/-!
# Finite prime Euler products

Definitions and quantitative estimates for the non-Fermat parts of the
normalized totient. The arguments in this module apply to any finite sets of
odd primes, regardless of Fermat-primality questions.
-/

namespace Erdos1003.Spectral

open scoped Nat Topology
open Finset Filter

/-- A prime's Euler factor, as a positive rational when `p` is prime. -/
def primeEulerFactorQ (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

/-- The corresponding real factor. -/
noncomputable def primeEulerFactor (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹

def primeEulerProdQ (S : Finset ℕ) : ℚ := ∏ p ∈ S, primeEulerFactorQ p
noncomputable def primeEulerProd (S : Finset ℕ) : ℝ := ∏ p ∈ S, primeEulerFactor p

lemma primeEulerFactor_cast (p : ℕ) : (primeEulerFactorQ p : ℝ) = primeEulerFactor p := by
  simp [primeEulerFactorQ, primeEulerFactor]

lemma primeEulerProd_cast (S : Finset ℕ) : (primeEulerProdQ S : ℝ) = primeEulerProd S := by
  simp only [primeEulerProdQ, primeEulerProd, Rat.cast_prod, primeEulerFactor_cast]

lemma primeEulerFactor_pos {p : ℕ} (hp : Nat.Prime p) : 0 < primeEulerFactor p := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold primeEulerFactor
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hpR)

lemma primeEulerFactor_le_one {p : ℕ} (hp : Nat.Prime p) : primeEulerFactor p ≤ 1 := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  unfold primeEulerFactor
  linarith [inv_nonneg.mpr hpR.le]

lemma primeEulerFactorQ_pos {p : ℕ} (hp : Nat.Prime p) : 0 < primeEulerFactorQ p := by
  apply (Rat.cast_pos (K := ℝ)).mp
  rw [primeEulerFactor_cast]
  exact primeEulerFactor_pos hp

lemma primeEulerProd_pos {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    0 < primeEulerProd S := by
  apply Finset.prod_pos
  intro p hp
  exact primeEulerFactor_pos (hs p hp)

lemma primeEulerProd_le_one {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    primeEulerProd S ≤ 1 := by
  apply Finset.prod_le_one
  · intro p hp
    exact (primeEulerFactor_pos (hs p hp)).le
  · intro p hp
    exact primeEulerFactor_le_one (hs p hp)

lemma primeEulerProdQ_pos {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    0 < primeEulerProdQ S := by
  apply Finset.prod_pos
  intro p hp
  exact primeEulerFactorQ_pos (hs p hp)

/-- Odd-prime Euler factors all have rational height zero. -/
theorem ratHeight_primeEulerFactorQ {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ratHeight (primeEulerFactorQ p) = 0 := by
  have hpred : 0 < p-1 := by have := hp.two_le; omega
  have hpeq : primeEulerFactorQ p = ((p-1 : ℕ) : ℚ) / p := by
    unfold primeEulerFactorQ
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    have hpne : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
    norm_num
  rw [hpeq, ratHeight_nat_div hpred hp.pos]
  have hh := height_prime_pred hp hp2
  simp only [ratioHeight, hh, sub_self]

/-- Any finite product of odd-prime Euler factors has height zero. -/
theorem ratHeight_primeEulerProdQ {S : Finset ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2) : ratHeight (primeEulerProdQ S) = 0 := by
  rw [primeEulerProdQ, ratHeight_prod]
  · apply Finset.sum_eq_zero
    intro p hp
    exact ratHeight_primeEulerFactorQ (hs p hp).1 (hs p hp).2
  · intro p hp
    exact primeEulerFactorQ_pos (hs p hp).1

/-- If each factor lies in `[0,1]` and is at most `ε` below one, the whole
finite product is at most `card(S)*ε` below one. -/
theorem finite_product_defect_le_card {α : Type*} (S : Finset α) (f : α → ℝ) (ε : ℝ)
    (h0 : ∀ a ∈ S, 0 ≤ f a) (h1 : ∀ a ∈ S, f a ≤ 1)
    (he : ∀ a ∈ S, 1 - f a ≤ ε) :
    1 - ∏ a ∈ S, f a ≤ S.card * ε := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a S)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a S)
    have hae : 1 - f a ≤ ε := he a (Finset.mem_insert_self a S)
    have hS0 : ∀ x ∈ S, 0 ≤ f x := by intro x hx; exact h0 x (Finset.mem_insert_of_mem hx)
    have hS1 : ∀ x ∈ S, f x ≤ 1 := by intro x hx; exact h1 x (Finset.mem_insert_of_mem hx)
    have hSe : ∀ x ∈ S, 1 - f x ≤ ε := by intro x hx; exact he x (Finset.mem_insert_of_mem hx)
    have hprod : (∏ x ∈ S, f x) ≤ 1 := Finset.prod_le_one hS0 hS1
    have hnonneg := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hprod)
    have hih := ih hS0 hS1 hSe
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    nlinarith

/-- Omitting at most `K` prime factors larger than `B` changes the product by
at most `K/(B+1)`. -/
theorem primeEulerProd_large_defect {S : Finset ℕ} {K B : ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p) (hcard : S.card ≤ K)
    (hlarge : ∀ p ∈ S, B < p) :
    1 - primeEulerProd S ≤ (K:ℝ) / (B+1 : ℕ) := by
  have hb : (0:ℝ) < (B+1 : ℕ) := by exact_mod_cast (show 0 < B+1 by omega)
  have hfac : ∀ p ∈ S, 1 - primeEulerFactor p ≤ 1 / ((B+1 : ℕ) : ℝ) := by
    intro p hp
    have hpR : (((B+1 : ℕ) : ℝ)) ≤ p := by exact_mod_cast (show B+1 ≤ p from by
      have := hlarge p hp; omega)
    have h := one_div_le_one_div_of_le hb hpR
    simpa [primeEulerFactor, one_div] using h
  have hdef := finite_product_defect_le_card S primeEulerFactor
    (1 / ((B+1 : ℕ) : ℝ))
    (fun p hp => (primeEulerFactor_pos (hs p hp)).le)
    (fun p hp => primeEulerFactor_le_one (hs p hp)) hfac
  have hc : (S.card : ℝ) ≤ K := by exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 1 / ((B+1 : ℕ) : ℝ))
  change 1 - primeEulerProd S ≤ (K:ℝ) / ((B+1 : ℕ) : ℝ)
  unfold primeEulerProd
  simp only [div_eq_mul_inv, one_mul] at hdef hmul ⊢
  exact hdef.trans hmul

end Erdos1003.Spectral
