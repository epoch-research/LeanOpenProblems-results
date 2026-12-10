import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith

/-!
# Finite probability vectors from nonnegative-cost oracles

A probability vector has just real weights, nonnegativity, and normalization.
For a finite, price-independent family of outcomes, a cheap outcome for every
nonnegative cost vector is equivalent to ONE probability vector with all
coordinate expectations dominated by the prescribed vector. The proof uses
strong convex separation of a finite convex hull and a closed lower box.
No strict slack in the coordinate bounds is required.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace FiniteLaw

/-- An explicit finite real probability vector, not a structure containing
any desired marginal or support conclusion. -/
structure Distribution (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace Distribution

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

noncomputable def expectation (μ : Distribution Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

/-- Probability of an event, with no measurability machinery needed. -/
noncomputable def prob (μ : Distribution Ω) (P : Ω → Prop) : ℝ :=
  ∑ x, if P x then μ.weight x else 0

/-- A deterministic law is an ordinary probability vector too. -/
noncomputable def pointMass (x : Ω) : Distribution Ω where
  weight y := if y = x then 1 else 0
  nonneg y := by split_ifs <;> norm_num
  total := by simp

lemma prob_pointMass (x : Ω) (P : Ω → Prop) :
    (pointMass x).prob P = if P x then 1 else 0 := by
  unfold prob pointMass
  calc
    (∑ y, if P y then (if y = x then (1 : ℝ) else 0) else 0) =
        ∑ y, if y = x then (if P y then (1 : ℝ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      split_ifs <;> rfl
    _ = _ := by simp

lemma weight_le_prob (μ : Distribution Ω) (P : Ω → Prop) {x : Ω} (hx : P x) :
    μ.weight x ≤ μ.prob P := by
  calc
    μ.weight x = (if P x then μ.weight x else 0) := (if_pos hx).symm
    _ ≤ μ.prob P := by
      unfold prob
      exact Finset.single_le_sum (f := fun y => if P y then μ.weight y else 0)
        (fun y _ => by
          split_ifs
          · exact μ.nonneg y
          · exact le_rfl) (Finset.mem_univ x)

lemma prob_nonneg (μ : Distribution Ω) (P : Ω → Prop) : 0 ≤ μ.prob P := by
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact μ.nonneg x
  · exact le_rfl

lemma prob_le_one (μ : Distribution Ω) (P : Ω → Prop) : μ.prob P ≤ 1 := by
  rw [← μ.total]
  apply Finset.sum_le_sum
  intro x _
  split_ifs
  · exact le_rfl
  · exact μ.nonneg x

lemma prob_eq_expectation (μ : Distribution Ω) (P : Ω → Prop) :
    μ.prob P = μ.expectation (fun x => if P x then 1 else 0) := by
  simp only [prob, expectation, mul_ite, mul_one, mul_zero]

lemma prob_eq_zero_of_support (μ : Distribution Ω) (P : Ω → Prop)
    (h : ∀ x, 0 < μ.weight x → ¬P x) : μ.prob P = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : P x
  · have hz : μ.weight x = 0 := le_antisymm
      (le_of_not_gt fun hp => h x hp hx) (μ.nonneg x)
    simp [hx, hz]
  · simp [hx]

lemma exists_pos (μ : Distribution Ω) : ∃ x, 0 < μ.weight x := by
  have h : 0 < ∑ x, μ.weight x := by rw [μ.total]; exact zero_lt_one
  simpa only [Finset.mem_univ, true_and] using
    (Finset.sum_pos_iff_of_nonneg (fun x _ => μ.nonneg x)).mp h

/-- Some positive-support outcome is at most its expectation, including when
the expectation bound is attained exactly. -/
lemma exists_le_expectation (μ : Distribution Ω) (f : Ω → ℝ) :
    ∃ x, 0 < μ.weight x ∧ f x ≤ μ.expectation f := by
  obtain ⟨x₀, hx₀⟩ := μ.exists_pos
  let S := Finset.univ.filter (fun x => 0 < μ.weight x)
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image f
    ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  refine ⟨x, (Finset.mem_filter.mp hx).2, ?_⟩
  calc
    f x = ∑ y, μ.weight y * f x := by rw [← Finset.sum_mul, μ.total, one_mul]
    _ ≤ μ.expectation f := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : 0 < μ.weight y
      · exact mul_le_mul_of_nonneg_left
          (hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)) (μ.nonneg y)
      · have hz : μ.weight y = 0 := le_antisymm (le_of_not_gt hy) (μ.nonneg y)
        simp only [hz, zero_mul, le_refl]

/-- Pushforward, still as a real vector on the entire finite target type. -/
noncomputable def map (μ : Distribution Ω) (f : Ω → Ω') : Distribution Ω' where
  weight y := ∑ x, if f x = y then μ.weight x else 0
  nonneg y := Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact μ.nonneg x
    · exact le_rfl
  total := by
    rw [Finset.sum_comm]
    simpa using μ.total

lemma map_pos_iff (μ : Distribution Ω) (f : Ω → Ω') (y : Ω') :
    0 < (μ.map f).weight y ↔ ∃ x, f x = y ∧ 0 < μ.weight x := by
  change 0 < (∑ x, if f x = y then μ.weight x else 0) ↔ _
  rw [Finset.sum_pos_iff_of_nonneg (fun x _ => by
    split_ifs
    · exact μ.nonneg x
    · exact le_rfl)]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx⟩
    by_cases hxy : f x = y
    · exact ⟨x, hxy, by simpa [hxy] using hx⟩
    · simp [hxy] at hx
  · rintro ⟨x, hxy, hx⟩
    exact ⟨x, by simpa [hxy] using hx⟩

lemma expectation_map (μ : Distribution Ω) (f : Ω → Ω') (g : Ω' → ℝ) :
    (μ.map f).expectation g = μ.expectation (fun x => g (f x)) := by
  simp only [expectation, map, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

end Distribution

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- Extract a real probability vector on the original index type, even when
several indices have the same vector. -/
lemma exists_distribution_of_mem_convexHull_range (v : Ω → ι → ℝ) {z : ι → ℝ}
    (hz : z ∈ convexHull ℝ (Set.range v)) :
    ∃ μ : Distribution Ω, ∀ i, μ.expectation (fun x => v x i) = z i := by
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨S, w, hw, hsum, heq⟩ := hz
  let μ : Distribution Ω := {
    weight := fun x => if x ∈ S then w x else 0
    nonneg := fun x => by
      split_ifs with hx
      · exact hw x hx
      · exact le_rfl
    total := by simpa only [Finset.sum_ite_mem_eq] using hsum
  }
  refine ⟨μ, fun i => ?_⟩
  rw [Finset.affineCombination_eq_linear_combination S v w hsum] at heq
  have hi := congrFun heq i
  simpa only [Distribution.expectation, μ, ite_mul, zero_mul,
    Finset.sum_ite_mem_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi

/-- The separation step. A closed LOWER box is used instead of an upper-closed
Minkowski sum; its downward rays force every separating coefficient to be
nonnegative. Both index types may be empty. -/
lemma exists_convexHull_le_of_nonnegative_cost (v : Ω → ι → ℝ) (b : ι → ℝ)
    (horacle : ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) →
      ∃ x, (∑ i, c i * v x i) ≤ ∑ i, c i * b i) :
    ∃ z ∈ convexHull ℝ (Set.range v), z ≤ b := by
  by_contra hn
  have hdisj : Disjoint (Set.Iic b) (convexHull ℝ (Set.range v)) := by
    apply Set.disjoint_left.mpr
    intro z hz hk
    exact hn ⟨z, hk, hz⟩
  obtain ⟨f, a, d, hlow, had, hhigh⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic b) isClosed_Iic (convex_convexHull ℝ _)
    ((Set.finite_range v).isCompact_convexHull ℝ) hdisj
  let c : ι → ℝ := fun i => f (Pi.single i 1)
  have hc : ∀ i, 0 ≤ c i := by
    intro i
    by_contra hi
    have hneg : c i < 0 := lt_of_not_ge hi
    obtain ⟨r, hr, hfar⟩ := exists_pos_lt_mul (neg_pos.mpr hneg) (a - f b)
    have hbox : b - r • Pi.single i (1 : ℝ) ∈ Set.Iic b := by
      intro j
      change b j - r * ((Pi.single i (1 : ℝ) : ι → ℝ) j) ≤ b j
      have he : (0 : ι → ℝ) ≤ Pi.single i 1 := Pi.single_nonneg.mpr zero_le_one
      exact sub_le_self _ (mul_nonneg hr.le (he j))
    have h := hlow _ hbox
    rw [map_sub, map_smul] at h
    change f b - r * c i < a at h
    nlinarith
  have hrepr (z : ι → ℝ) : f z = ∑ i, c i * z i := by
    have heq : (∑ i, z i • (Pi.single i 1 : ι → ℝ)) = z := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    calc
      f z = f (∑ i, z i • (Pi.single i 1 : ι → ℝ)) := congrArg f heq.symm
      _ = ∑ i, c i * z i := by simp [map_sum, map_smul, c, mul_comm]
  obtain ⟨x, hx⟩ := horacle c hc
  have h₁ := hlow b (show b ≤ b from le_rfl)
  have h₂ := hhigh (v x) (subset_convexHull ℝ (Set.range v) (Set.mem_range_self x))
  rw [hrepr] at h₁ h₂
  linarith

/-- **Finite nonnegative-cost oracle ⇔ dominated expectation law.**
`good` is a price-independent predicate on actual outcomes. It is required
only on positive support, not on zero-probability elements of the finite type.
There are no sign assumptions on the outcome vectors or the upper bound. -/
theorem nonnegative_cost_oracle_iff (good : Ω → Prop) (v : Ω → ι → ℝ) (b : ι → ℝ) :
    (∀ c : ι → ℝ, (∀ i, 0 ≤ c i) →
      ∃ x, good x ∧ (∑ i, c i * v x i) ≤ ∑ i, c i * b i) ↔
    ∃ μ : Distribution Ω, (∀ x, 0 < μ.weight x → good x) ∧
      ∀ i, μ.expectation (fun x => v x i) ≤ b i := by
  constructor
  · intro horacle
    obtain ⟨z, hz, hzb⟩ := exists_convexHull_le_of_nonnegative_cost
      (fun x : {x // good x} => v x.val) b (by
        intro c hc
        obtain ⟨x, hx, hcost⟩ := horacle c hc
        exact ⟨⟨x, hx⟩, hcost⟩)
    obtain ⟨μ, hμ⟩ := exists_distribution_of_mem_convexHull_range _ hz
    refine ⟨μ.map Subtype.val, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, _⟩ := (μ.map_pos_iff Subtype.val x).mp hx
      exact hy ▸ y.property
    · intro i
      rw [Distribution.expectation_map, hμ i]
      exact hzb i
  · rintro ⟨μ, hgood, hb⟩ c hc
    obtain ⟨x, hx, hcost⟩ := μ.exists_le_expectation (fun x => ∑ i, c i * v x i)
    refine ⟨x, hgood x hx, hcost.trans ?_⟩
    calc
      μ.expectation (fun x => ∑ i, c i * v x i) =
          ∑ i, c i * μ.expectation (fun x => v x i) := by
        simp only [Distribution.expectation, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ ≤ ∑ i, c i * b i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hc i)

/-- Event-indicator specialization: one law controls EVERY coordinate event.
The marginal is the explicit sum of probabilities of outcomes selecting it. -/
theorem nonnegative_cost_oracle_iff_marginals (good : Ω → Prop)
    (selects : Ω → ι → Prop) (b : ι → ℝ) :
    (∀ c : ι → ℝ, (∀ i, 0 ≤ c i) →
      ∃ x, good x ∧ (∑ i, if selects x i then c i else 0) ≤ ∑ i, c i * b i) ↔
    ∃ μ : Distribution Ω, (∀ x, 0 < μ.weight x → good x) ∧
      ∀ i, μ.prob (fun x => selects x i) ≤ b i := by
  simpa only [mul_ite, mul_one, mul_zero, Distribution.prob_eq_expectation] using
    (nonnegative_cost_oracle_iff good (fun x i => if selects x i then 1 else 0) b)

end FiniteLaw
