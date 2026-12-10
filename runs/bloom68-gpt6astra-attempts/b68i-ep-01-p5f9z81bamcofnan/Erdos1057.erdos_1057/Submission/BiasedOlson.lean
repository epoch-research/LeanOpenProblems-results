import Submission.OlsonBound

/-!
# A biased version of the conditional Olson bound

All probabilities here are finite sums.  Independently retaining an index with
parameter `2 * θ a`, and then choosing a uniform subset of the retained indices,
has the same subset weights as independent selection with parameter `θ a`.
The thinning identity below is proved, not assumed.

The product-one threshold is an explicit hypothesis, uniform over assignments.
In particular, this module does not establish that hypothesis for endpoint prime
pools and does not solve the original Erdős problem.
-/

open scoped BigOperators

namespace Erdos1057.Auxiliary

variable {α : Type*} [DecidableEq α]

private def bernoulliWeight (P : Finset α) (θ : α → ℝ) (U : Finset α) : ℝ :=
  (∏ a ∈ U, θ a) * ∏ a ∈ P \ U, (1 - θ a)

private def bernoulliSum (P : Finset α) (θ : α → ℝ) (F : Finset α → ℝ) : ℝ :=
  ∑ U ∈ P.powerset, bernoulliWeight P θ U * F U

private lemma bernoulliWeight_insert_notMem (P U : Finset α) (θ : α → ℝ)
    {a : α} (haP : a ∉ P) (haU : a ∉ U) :
    bernoulliWeight (insert a P) θ U = (1 - θ a) * bernoulliWeight P θ U := by
  unfold bernoulliWeight
  rw [Finset.insert_sdiff_of_notMem P haU, Finset.prod_insert]
  · ring
  · exact fun h ↦ haP (Finset.mem_sdiff.mp h).1

private lemma bernoulliWeight_insert_insert (P U : Finset α) (θ : α → ℝ)
    {a : α} (haP : a ∉ P) (haU : a ∉ U) :
    bernoulliWeight (insert a P) θ (insert a U) = θ a * bernoulliWeight P θ U := by
  unfold bernoulliWeight
  rw [Finset.prod_insert haU, Finset.insert_sdiff_insert,
    Finset.sdiff_insert_of_notMem haP]
  ring

private lemma bernoulliSum_insert (P : Finset α) (θ : α → ℝ) (F : Finset α → ℝ)
    {a : α} (haP : a ∉ P) :
    bernoulliSum (insert a P) θ F =
      (1 - θ a) * bernoulliSum P θ F +
        θ a * bernoulliSum P θ (fun U ↦ F (insert a U)) := by
  unfold bernoulliSum
  rw [Finset.sum_powerset_insert haP, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro U hU
    have haU : a ∉ U := fun h ↦ haP (Finset.mem_powerset.mp hU h)
    rw [bernoulliWeight_insert_notMem P U θ haP haU]
    ring
  · apply Finset.sum_congr rfl
    intro U hU
    have haU : a ∉ U := fun h ↦ haP (Finset.mem_powerset.mp hU h)
    rw [bernoulliWeight_insert_insert P U θ haP haU]
    ring

/-- Exact finite thinning: retain indices with parameters `2 * θ`, then average
uniformly over subsets of the retained set.  No bounds on `θ` or `F` are needed
for this algebraic identity. -/
theorem powerset_thinning_identity (P : Finset α) (θ : α → ℝ) (F : Finset α → ℝ) :
    (∑ U ∈ P.powerset,
      ((∏ a ∈ U, θ a) * ∏ a ∈ P \ U, (1 - θ a)) * F U) =
    ∑ S ∈ P.powerset,
      ((∏ a ∈ S, (2 * θ a)) * ∏ a ∈ P \ S, (1 - 2 * θ a)) *
        ((∑ U ∈ S.powerset, F U) / (2 : ℝ) ^ S.card) := by
  change bernoulliSum P θ F =
    bernoulliSum P (fun a ↦ 2 * θ a)
      (fun S ↦ (∑ U ∈ S.powerset, F U) / (2 : ℝ) ^ S.card)
  induction P using Finset.induction_on generalizing F with
  | empty => simp [bernoulliSum, bernoulliWeight]
  | @insert a P haP ih =>
      rw [bernoulliSum_insert P θ F haP,
        ih F, ih (fun U ↦ F (insert a U)),
        bernoulliSum_insert P (fun a ↦ 2 * θ a) _ haP]
      unfold bernoulliSum
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      have haS : a ∉ S := fun h ↦ haP (Finset.mem_powerset.mp hS h)
      dsimp only
      rw [Finset.sum_powerset_insert haS, Finset.card_insert_of_notMem haS, pow_succ]
      ring

private lemma bernoulliWeight_nonneg (P U : Finset α) (θ : α → ℝ) (hUP : U ⊆ P)
    (hθ : ∀ a ∈ P, 0 ≤ θ a ∧ θ a ≤ 1) : 0 ≤ bernoulliWeight P θ U := by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun a ha ↦ (hθ a (hUP ha)).1)
  · exact Finset.prod_nonneg (fun a ha ↦ sub_nonneg.mpr (hθ a (Finset.mem_sdiff.mp ha).1).2)

private lemma bernoulliWeight_sum (P : Finset α) (θ : α → ℝ) :
    ∑ U ∈ P.powerset, bernoulliWeight P θ U = 1 := by
  unfold bernoulliWeight
  rw [← Finset.prod_add]
  simp

/-- If every uniform restriction has average at least `c`, then independent
subset selection with parameters in `[0, 1/2]` also has average at least `c`.
This applies to arbitrary real-valued functions, not just indicators. -/
theorem biased_powerset_sum_ge_of_uniform (P : Finset α) (θ : α → ℝ)
    (F : Finset α → ℝ) (c : ℝ)
    (hθ : ∀ a ∈ P, 0 ≤ θ a ∧ θ a ≤ (1 : ℝ) / 2)
    (hF : ∀ S ⊆ P, c ≤ (∑ U ∈ S.powerset, F U) / (2 : ℝ) ^ S.card) :
    c ≤ ∑ U ∈ P.powerset,
      ((∏ a ∈ U, θ a) * ∏ a ∈ P \ U, (1 - θ a)) * F U := by
  rw [powerset_thinning_identity]
  change c ≤ ∑ S ∈ P.powerset, bernoulliWeight P (fun a ↦ 2 * θ a) S *
    ((∑ U ∈ S.powerset, F U) / (2 : ℝ) ^ S.card)
  have hretain : ∀ a ∈ P, 0 ≤ 2 * θ a ∧ 2 * θ a ≤ 1 := by
    intro a ha
    obtain ⟨h0, hhalf⟩ := hθ a ha
    constructor <;> linarith
  calc
    c = ∑ S ∈ P.powerset, bernoulliWeight P (fun a ↦ 2 * θ a) S * c := by
      rw [← Finset.sum_mul, bernoulliWeight_sum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun S hS ↦
      mul_le_mul_of_nonneg_left (hF S (Finset.mem_powerset.mp hS))
        (bernoulliWeight_nonneg P S _ (Finset.mem_powerset.mp hS) hretain)

variable {G : Type*} [CommGroup G]

open scoped Classical in
private lemma product_one_uniform_probability_ge (D : ℕ) (hDpos : 1 ≤ D)
    (hD : ∀ (S : Finset α) (f : α → G), D ≤ S.card →
      ∃ U ⊆ S, U.Nonempty ∧ (∏ a ∈ U, f a) = 1)
    (P : Finset α) (g : α → G) :
    1 / (2 : ℝ) ^ (D - 1) ≤
      ((P.powerset.filter fun U ↦ (∏ a ∈ U, g a) = 1).card : ℝ) /
        (2 : ℝ) ^ P.card := by
  classical
  have hcount := product_one_subset_count_ge_two_pow D hD P g
  have hexp : P.card ≤ (P.card + 1 - D) + (D - 1) := by omega
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    1 * (2 : ℝ) ^ P.card = (2 : ℝ) ^ P.card := one_mul _
    _ ≤ (2 : ℝ) ^ ((P.card + 1 - D) + (D - 1)) :=
      pow_le_pow_right₀ (by norm_num) hexp
    _ = (2 : ℝ) ^ (P.card + 1 - D) * (2 : ℝ) ^ (D - 1) := pow_add _ _ _
    _ ≤ ((P.powerset.filter fun U ↦ (∏ a ∈ U, g a) = 1).card : ℝ) *
        (2 : ℝ) ^ (D - 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)

open scoped Classical in
/-- The biased product-one bound under an explicit uniform product-one threshold.
The lower bound also holds when `P.card < D`, when `P` is empty, and at parameters
`θ a = 0` or `θ a = 1/2`.  No hypotheses on `θ` outside `P` are imposed. -/
theorem product_one_subset_biased_probability_ge (D : ℕ) (hDpos : 1 ≤ D)
    (hD : ∀ (S : Finset α) (f : α → G), D ≤ S.card →
      ∃ U ⊆ S, U.Nonempty ∧ (∏ a ∈ U, f a) = 1)
    (P : Finset α) (g : α → G) (θ : α → ℝ)
    (hθ : ∀ a ∈ P, 0 ≤ θ a ∧ θ a ≤ (1 : ℝ) / 2) :
    1 / (2 : ℝ) ^ (D - 1) ≤
      ∑ U ∈ (P.powerset.filter fun U ↦ (∏ a ∈ U, g a) = 1),
        (∏ a ∈ U, θ a) * ∏ a ∈ P \ U, (1 - θ a) := by
  classical
  have h := biased_powerset_sum_ge_of_uniform P θ
    (fun U ↦ if (∏ a ∈ U, g a) = 1 then 1 else 0)
    (1 / (2 : ℝ) ^ (D - 1)) hθ (by
      intro S hSP
      simpa using product_one_uniform_probability_ge D hDpos hD S g)
  simpa [Finset.sum_filter] using h

end Erdos1057.Auxiliary
