import Submission.LowerInterpolation

/-!
# A finite pairwise-independent second moment argument

All sums are ordinary finite sums over `ℚ`; no measure-theory or full mutual
independence is required.  The hypotheses say that the indicators of the
potential edges have common mean `p` and distinct indicators have joint mean
`p²`.  An entirely unrelated bad set is allowed.  This is the finite
Chebyshev/union-bound step used in the random-algebraic construction.
-/

open Finset
open scoped BigOperators Classical

namespace E571LowerDensity

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

/-- A `0`/`1` indicator, as a rational number. -/
noncomputable def edgeIndicator (R : Ω → I → Prop) (ω : Ω) (i : I) : ℚ :=
  if R ω i then 1 else 0

/-- Number of present potential edges at a coefficient choice. -/
noncomputable def edgeCount (R : Ω → I → Prop) (ω : Ω) : ℕ :=
  (Finset.univ.filter (R ω)).card

lemma sum_edgeIndicator (R : Ω → I → Prop) (ω : Ω) :
    ∑ i, edgeIndicator R ω i = (edgeCount R ω : ℚ) := by
  classical
  simpa only [edgeIndicator, edgeCount] using (Finset.sum_boole (R ω) Finset.univ :
    (∑ i, if R ω i then (1 : ℚ) else 0) = _)

lemma edgeIndicator_sq (R : Ω → I → Prop) (ω : Ω) (i : I) :
    edgeIndicator R ω i ^ 2 = edgeIndicator R ω i := by
  classical
  by_cases h : R ω i <;> simp [edgeIndicator, h]

/-- Pairwise independence gives the exact centered second moment, including
its diagonal term.  `Ω` need not be equipped with any probability structure. -/
theorem pairwise_indicator_centered_second_moment (R : Ω → I → Prop) (p : ℚ)
    (hone : ∀ i, ∑ ω, edgeIndicator R ω i = (Fintype.card Ω : ℚ) * p)
    (htwo : ∀ i j, i ≠ j →
      ∑ ω, edgeIndicator R ω i * edgeIndicator R ω j = (Fintype.card Ω : ℚ) * p^2) :
    ∑ ω, ((edgeCount R ω : ℚ) - (Fintype.card I : ℚ) * p)^2 =
      (Fintype.card Ω : ℚ) * (Fintype.card I : ℚ) * (p - p^2) := by
  classical
  have hdiag (i : I) :
      ∑ ω, (edgeIndicator R ω i - p) * (edgeIndicator R ω i - p) =
        (Fintype.card Ω : ℚ) * (p - p^2) := by
    have hsq : ∑ ω, edgeIndicator R ω i * edgeIndicator R ω i =
        (Fintype.card Ω : ℚ) * p := by
      simpa only [← pow_two, edgeIndicator_sq] using hone i
    calc
      _ = (∑ ω, edgeIndicator R ω i * edgeIndicator R ω i) -
          2 * p * (∑ ω, edgeIndicator R ω i) + (Fintype.card Ω : ℚ) * p^2 := by
            simp only [sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const_zero,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
      _ = _ := by rw [hsq, hone]; ring
  have hoff (i j : I) (hij : i ≠ j) :
      ∑ ω, (edgeIndicator R ω i - p) * (edgeIndicator R ω j - p) = 0 := by
    calc
      _ = (∑ ω, edgeIndicator R ω i * edgeIndicator R ω j) -
          p * (∑ ω, edgeIndicator R ω i) - p * (∑ ω, edgeIndicator R ω j) +
            (Fintype.card Ω : ℚ) * p^2 := by
            simp only [sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const_zero,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
      _ = 0 := by rw [htwo i j hij, hone i, hone j]; ring
  have hpoint (ω : Ω) :
      ((edgeCount R ω : ℚ) - (Fintype.card I : ℚ) * p)^2 =
        ∑ i, ∑ j, (edgeIndicator R ω i - p) * (edgeIndicator R ω j - p) := by
    have he : ∑ i, (edgeIndicator R ω i - p) =
        (edgeCount R ω : ℚ) - (Fintype.card I : ℚ) * p := by
      simp only [Finset.sum_sub_distrib, sum_edgeIndicator, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    rw [← he, pow_two, Finset.sum_mul_sum]
  calc
    _ = ∑ ω, ∑ i, ∑ j, (edgeIndicator R ω i - p) * (edgeIndicator R ω j - p) := by
      apply Finset.sum_congr rfl
      intro ω _
      exact hpoint ω
    _ = ∑ i, ∑ j, ∑ ω, (edgeIndicator R ω i - p) * (edgeIndicator R ω j - p) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i : I, (Fintype.card Ω : ℚ) * (p - p^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · exact hdiag i
      · intro j _ hji
        exact hoff i j hji.symm
      · intro h
        exact (h (Finset.mem_univ i)).elim
    _ = _ := by simp [mul_assoc, mul_comm, mul_left_comm]

/-- The sum of squared deviations is at most `|Ω| μ`, where `μ=|I|p`. -/
theorem pairwise_indicator_variance_bound (R : Ω → I → Prop) (p : ℚ)
    (hone : ∀ i, ∑ ω, edgeIndicator R ω i = (Fintype.card Ω : ℚ) * p)
    (htwo : ∀ i j, i ≠ j →
      ∑ ω, edgeIndicator R ω i * edgeIndicator R ω j = (Fintype.card Ω : ℚ) * p^2) :
    ∑ ω, ((edgeCount R ω : ℚ) - (Fintype.card I : ℚ) * p)^2 ≤
      (Fintype.card Ω : ℚ) * ((Fintype.card I : ℚ) * p) := by
  rw [pairwise_indicator_centered_second_moment R p hone htwo]
  have hnonneg : 0 ≤ (Fintype.card Ω : ℚ) * (Fintype.card I : ℚ) := by positivity
  have hp : 0 ≤ p^2 := sq_nonneg p
  nlinarith

/-- A finite Chebyshev inequality in cardinal form. The threshold is exactly
half the mean; it also covers nonintegral means. -/
theorem low_edge_count_bound (R : Ω → I → Prop) (p : ℚ)
    (hone : ∀ i, ∑ ω, edgeIndicator R ω i = (Fintype.card Ω : ℚ) * p)
    (htwo : ∀ i j, i ≠ j →
      ∑ ω, edgeIndicator R ω i * edgeIndicator R ω j = (Fintype.card Ω : ℚ) * p^2)
    (hμ : 0 < (Fintype.card I : ℚ) * p) :
    (((Finset.univ.filter (fun ω => 2 * (edgeCount R ω : ℚ) <
        (Fintype.card I : ℚ) * p)).card : ℚ) * ((Fintype.card I : ℚ) * p)) ≤
        4 * (Fintype.card Ω : ℚ) := by
  classical
  let μ : ℚ := (Fintype.card I : ℚ) * p
  let low : Finset Ω := Finset.univ.filter fun ω => 2 * (edgeCount R ω : ℚ) < μ
  have hμ' : 0 < μ := hμ
  have hpoint (ω : Ω) (hω : ω ∈ low) : μ^2 / 4 ≤ ((edgeCount R ω : ℚ) - μ)^2 := by
    have hlt : 2 * (edgeCount R ω : ℚ) < μ := (Finset.mem_filter.mp hω).2
    nlinarith [sq_nonneg (μ / 2 - (edgeCount R ω : ℚ))]
  have hlow : (low.card : ℚ) * (μ^2 / 4) ≤
      ∑ ω ∈ low, ((edgeCount R ω : ℚ) - μ)^2 := by
    calc
      _ = ∑ _ω ∈ low, μ^2 / 4 := by simp
      _ ≤ _ := Finset.sum_le_sum hpoint
  have hsub : (∑ ω ∈ low, ((edgeCount R ω : ℚ) - μ)^2) ≤
      ∑ ω, ((edgeCount R ω : ℚ) - μ)^2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ low)
    intro ω _ _
    exact sq_nonneg _
  have hvar := pairwise_indicator_variance_bound R p hone htwo
  change (∑ ω, ((edgeCount R ω : ℚ) - μ)^2) ≤ (Fintype.card Ω : ℚ) * μ at hvar
  have hmul : ((low.card : ℚ) * μ) * μ ≤ (4 * (Fintype.card Ω : ℚ)) * μ := by
    nlinarith [hlow, hsub, hvar]
  have hresult := le_of_mul_le_mul_right hmul hμ'
  exact hresult

/-- Avoid an arbitrary exceptional set while retaining at least half the
mean number of edges.  The numerical condition is the union bound written
without dividing by `μ`: `ε + 4/μ < 1`. -/
theorem exists_good_dense_of_pairwise [Nonempty Ω]
    (R : Ω → I → Prop) (bad : Ω → Prop) (p ε : ℚ)
    (hone : ∀ i, ∑ ω, edgeIndicator R ω i = (Fintype.card Ω : ℚ) * p)
    (htwo : ∀ i j, i ≠ j →
      ∑ ω, edgeIndicator R ω i * edgeIndicator R ω j = (Fintype.card Ω : ℚ) * p^2)
    (hbad : ((Finset.univ.filter bad).card : ℚ) ≤ (Fintype.card Ω : ℚ) * ε)
    (hμ : 0 < (Fintype.card I : ℚ) * p)
    (hlarge : ε * ((Fintype.card I : ℚ) * p) + 4 < (Fintype.card I : ℚ) * p) :
    ∃ ω, ¬bad ω ∧ (Fintype.card I : ℚ) * p ≤ 2 * (edgeCount R ω : ℚ) := by
  classical
  let μ : ℚ := (Fintype.card I : ℚ) * p
  let low : Finset Ω := Finset.univ.filter fun ω => 2 * (edgeCount R ω : ℚ) < μ
  let bset : Finset Ω := Finset.univ.filter bad
  have hμ' : 0 < μ := hμ
  have hΩ : 0 < (Fintype.card Ω : ℚ) := by exact_mod_cast Fintype.card_pos
  have hlow : (low.card : ℚ) * μ ≤ 4 * (Fintype.card Ω : ℚ) :=
    low_edge_count_bound R p hone htwo hμ
  have hbad' : (bset.card : ℚ) ≤ (Fintype.card Ω : ℚ) * ε := hbad
  by_contra hn
  push Not at hn
  have hcover : (Finset.univ : Finset Ω) ⊆ bset ∪ low := by
    intro ω _
    by_cases hb : bad ω
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn ω hb⟩)
  have hcard : (Fintype.card Ω : ℚ) ≤ (bset.card : ℚ) + (low.card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le bset low)
  have hm := mul_le_mul_of_nonneg_right hcard (le_of_lt hμ')
  have hbμ := mul_le_mul_of_nonneg_right hbad' (le_of_lt hμ')
  have hstrict := mul_lt_mul_of_pos_left hlarge hΩ
  change (Fintype.card Ω : ℚ) * (ε * μ + 4) < (Fintype.card Ω : ℚ) * μ at hstrict
  nlinarith

#print axioms pairwise_indicator_centered_second_moment
#print axioms pairwise_indicator_variance_bound
#print axioms low_edge_count_bound
#print axioms exists_good_dense_of_pairwise

end E571LowerDensity
