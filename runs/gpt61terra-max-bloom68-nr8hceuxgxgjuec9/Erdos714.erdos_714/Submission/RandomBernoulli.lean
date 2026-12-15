import FormalConjecturesUtil

/-!
# Finite Bernoulli averages

Elementary finite product weights for independent Bernoulli variables.  These
lemmas use only finite sums and products; no measure theory is required.
-/

open Finset
open scoped BigOperators

namespace Erdos714Random

section Bernoulli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight of a Boolean configuration under independent `p`-Bernoulli trials. -/
noncomputable def bernoulliWeight (p : ℝ) (ω : ι → Bool) : ℝ :=
  ∏ i, if ω i then p else 1 - p

/-- Indicator that all coordinates in `s` are selected. -/
noncomputable def allOn (s : Finset ι) (ω : ι → Bool) : ℝ :=
  ∏ i ∈ s, if ω i then (1 : ℝ) else 0

omit [DecidableEq ι] in
lemma bernoulliWeight_nonneg (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ω : ι → Bool) :
    0 ≤ bernoulliWeight p ω := by
  classical
  unfold bernoulliWeight
  apply Finset.prod_nonneg
  intro i hi
  split_ifs <;> linarith

lemma allOn_eq (s : Finset ι) (ω : ι → Bool) :
    allOn s ω = if ∀ i ∈ s, ω i = true then 1 else 0 := by
  classical
  by_cases h : ∀ i ∈ s, ω i = true
  · rw [if_pos h]
    unfold allOn
    apply Finset.prod_eq_one
    intro i hi
    simp [h i hi]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, hω⟩ := h
    unfold allOn
    apply Finset.prod_eq_zero hi
    simp [hω]

/-- The product weights sum to one, even at the endpoints `p=0,1`. -/
lemma sum_bernoulliWeight (p : ℝ) : ∑ ω : ι → Bool, bernoulliWeight p ω = 1 := by
  classical
  unfold bernoulliWeight
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then p else 1 - p)]
  simp

/-- Every specified set of trials succeeds with weight `p ^ s.card`. -/
lemma sum_bernoulliWeight_mul_allOn (p : ℝ) (s : Finset ι) :
    ∑ ω : ι → Bool, bernoulliWeight p ω * allOn s ω = p ^ s.card := by
  classical
  have hfactor (ω : ι → Bool) :
      bernoulliWeight p ω * allOn s ω =
        ∏ i, (if ω i then p else 1-p) *
          (if i ∈ s then (if ω i then (1 : ℝ) else 0) else 1) := by
    unfold bernoulliWeight allOn
    rw [← Fintype.prod_ite_mem s (fun i => if ω i then (1 : ℝ) else 0)]
    exact (Finset.prod_mul_distrib).symm
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    (if b then p else 1-p) * (if i ∈ s then (if b then (1 : ℝ) else 0) else 1))]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  calc
    _ = ∏ x, (if x ∈ s then p else 1) := by
          apply Finset.prod_congr rfl
          intro x hx
          split_ifs <;> ring
    _ = p ^ s.card := by rw [Fintype.prod_ite_mem]; simp

end Bernoulli

end Erdos714Random
