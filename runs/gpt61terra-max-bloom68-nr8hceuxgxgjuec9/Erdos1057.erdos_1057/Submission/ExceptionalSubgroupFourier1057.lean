import Mathlib

/-!
# Finite Fourier positivity for an exceptional character subgroup

The results below are unconditional finite-group identities. They do not prove
any analytic character gap, shifted-prime estimate, or Carmichael count.
In particular, `bernoulli_subgroup_nonnegative` checks only the positivity
of the contribution from an entire character subgroup. No statement in this
file depends on `Submission.Spec` or on an admitted theorem.
-/

open scoped BigOperators

namespace SubgroupFourier1057

variable {H : Type*} [AddCommGroup H]

noncomputable def evaluation (K : AddSubgroup (AddChar H ℂ)) (g : H) : AddChar K ℂ where
  toFun := fun χ => (χ : AddChar H ℂ) g
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro χ ψ
    simp

theorem evaluation_zero_iff (K : AddSubgroup (AddChar H ℂ)) (g : H) :
    evaluation K g = 0 ↔ ∀ χ : K, (χ : AddChar H ℂ) g = 1 := by
  constructor
  · intro h χ
    have hh := DFunLike.congr_fun h χ
    change (χ : AddChar H ℂ) g = 1 at hh
    exact hh
  · intro h
    ext χ
    change (χ : AddChar H ℂ) g = 1
    exact h χ

theorem subgroup_orthogonality (K : AddSubgroup (AddChar H ℂ)) (g : H) [Fintype K]
    [Decidable (∀ χ : K, (χ : AddChar H ℂ) g = 1)] :
    (∑ χ : K, (χ : AddChar H ℂ) g) =
      if (∀ χ : K, (χ : AddChar H ℂ) g = 1) then (Fintype.card K : ℂ) else 0 := by
  classical
  change (∑ χ : K, evaluation K g χ) = _
  have hh := AddChar.sum_eq_ite (evaluation K g)
  by_cases h : ∀ χ : K, (χ : AddChar H ℂ) g = 1
  · have he : evaluation K g = 0 := (evaluation_zero_iff K g).2 h
    rw [if_pos h]
    simpa only [if_pos he] using hh
  · have he : evaluation K g ≠ 0 := by
      intro he
      exact h ((evaluation_zero_iff K g).1 he)
    rw [if_neg h]
    simpa only [if_neg he] using hh

noncomputable def annihilatorMass (K : AddSubgroup (AddChar H ℂ)) [Fintype K]
    (s : Finset H) (w : H → ℝ) : ℝ := by
  classical
  exact ∑ g ∈ s, if ∀ χ : K, (χ : AddChar H ℂ) g = 1 then w g else 0

theorem subgroup_mass_identity (K : AddSubgroup (AddChar H ℂ)) [Fintype K]
    (s : Finset H) (w : H → ℝ) :
    (∑ χ : K, ∑ g ∈ s, (w g : ℂ) * (χ : AddChar H ℂ) g) =
      (Fintype.card K : ℂ) * (annihilatorMass K s w : ℂ) := by
  classical
  calc
    _ = ∑ g ∈ s, ∑ χ : K, (w g : ℂ) * (χ : AddChar H ℂ) g := by rw [Finset.sum_comm]
    _ = ∑ g ∈ s, (w g : ℂ) * (if ∀ χ : K, (χ : AddChar H ℂ) g = 1
                                    then (Fintype.card K : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [← Finset.mul_sum, subgroup_orthogonality]
    _ = _ := by
      simp only [annihilatorMass, Complex.ofReal_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      by_cases hg' : ∀ χ : K, (χ : AddChar H ℂ) g = 1
      · simp only [if_pos hg']
        ring
      · simp only [if_neg hg', Complex.ofReal_zero, mul_zero]

theorem subgroup_weighted_nonnegative (K : AddSubgroup (AddChar H ℂ)) [Fintype K]
    (s : Finset H) (w : H → ℝ) (hw : ∀ g ∈ s, 0 ≤ w g) :
    0 ≤ (∑ χ : K, ∑ g ∈ s, (w g : ℂ) * (χ : AddChar H ℂ) g).re := by
  classical
  rw [subgroup_mass_identity]
  have hm : 0 ≤ annihilatorMass K s w := by
    dsimp [annihilatorMass]
    apply Finset.sum_nonneg
    intro g hg
    by_cases hg' : ∀ χ : K, (χ : AddChar H ℂ) g = 1
    · rw [if_pos hg']
      exact hw g hg
    · rw [if_neg hg']
  have hc : 0 ≤ (Fintype.card K : ℝ) := Nat.cast_nonneg _
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg hc hm

/-- Character evaluation sends a finite sum in the additive group to a product. -/
theorem char_finset_sum {α : Type*} (χ : AddChar H ℂ) (s : Finset α) (f : α → H) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

noncomputable def bernoulliSubgroupMass {α : Type*}
    (K : AddSubgroup (AddChar H ℂ)) [Fintype K]
    (P : Finset α) (f : α → H) (w : ℝ) : ℝ := by
  classical
  exact ∑ S ∈ P.powerset,
    if ∀ χ : K, (χ : AddChar H ℂ) (∑ p ∈ S, f p) = 1
    then w^S.card * (1-w)^(P\S).card else 0

theorem bernoulli_expansion {α : Type*} [DecidableEq α] (P : Finset α) (f : α → H)
    (w : ℝ) (χ : AddChar H ℂ) :
    (∏ p ∈ P, ((1-(w:ℂ)) + (w:ℂ)*χ (f p))) =
      ∑ S ∈ P.powerset,
      ((w^S.card*(1-w)^(P\S).card : ℝ) : ℂ) * χ (∑ p ∈ S, f p) := by
  classical
  have hcomm : ∀ p ∈ P, ((1-(w:ℂ)) + (w:ℂ)*χ (f p)) =
      ((w:ℂ)*χ (f p) + (1-(w:ℂ))) := by
    intro p hp
    ring
  rw [Finset.prod_congr rfl hcomm, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← char_finset_sum]
  push_cast
  ring

theorem subgroup_bernoulli_identity {α : Type*}
    (K : AddSubgroup (AddChar H ℂ)) [Fintype K]
    (P : Finset α) (f : α → H) (w : ℝ) :
    (∑ χ : K, ∏ p ∈ P, ((1-(w:ℂ)) + (w:ℂ)*(χ : AddChar H ℂ) (f p))) =
      (Fintype.card K : ℂ) * (bernoulliSubgroupMass K P f w : ℂ) := by
  classical
  simp_rw [bernoulli_expansion]
  rw [Finset.sum_comm]
  calc
    _ = ∑ S ∈ P.powerset,
      ((w^S.card*(1-w)^(P\S).card : ℝ) : ℂ) *
      (if ∀ χ : K, (χ : AddChar H ℂ) (∑ p ∈ S, f p) = 1
       then (Fintype.card K : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [← Finset.mul_sum, subgroup_orthogonality]
    _ = _ := by
      simp only [bernoulliSubgroupMass, Complex.ofReal_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases h : ∀ χ : K, (χ : AddChar H ℂ) (∑ p ∈ S, f p) = 1
      · simp only [if_pos h]
        ring
      · simp only [if_neg h, Complex.ofReal_zero, mul_zero]

theorem bernoulli_subgroup_nonnegative {α : Type*}
    (K : AddSubgroup (AddChar H ℂ)) [Fintype K]
    (P : Finset α) (f : α → H) (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    0 ≤ (∑ χ : K, ∏ p ∈ P, ((1-(w:ℂ)) + (w:ℂ)*(χ : AddChar H ℂ) (f p))).re := by
  classical
  rw [subgroup_bernoulli_identity]
  have hm : 0 ≤ bernoulliSubgroupMass K P f w := by
    dsimp [bernoulliSubgroupMass]
    apply Finset.sum_nonneg
    intro S hS
    by_cases h : ∀ χ : K, (χ : AddChar H ℂ) (∑ p ∈ S, f p) = 1
    · rw [if_pos h]
      exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
    · rw [if_neg h]
  have hc : 0 ≤ (Fintype.card K : ℝ) := Nat.cast_nonneg _
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg hc hm

#print axioms subgroup_bernoulli_identity
#print axioms bernoulli_subgroup_nonnegative
#print axioms subgroup_mass_identity
#print axioms subgroup_weighted_nonnegative
#print axioms subgroup_orthogonality
end SubgroupFourier1057
