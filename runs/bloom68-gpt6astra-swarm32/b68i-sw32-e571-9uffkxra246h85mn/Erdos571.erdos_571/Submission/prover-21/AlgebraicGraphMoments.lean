import Submission.AlgebraicGraph
import Submission.FiniteSecondMoment

/-! First and second moments, and concentration, for random-algebraic graphs. -/

namespace Erdos571

open MvPolynomial SimpleGraph
open scoped ENNReal

section PMFReal

variable {Ω : Type*} [Fintype Ω]

theorem finite_pmf_toReal_sum (p : PMF Ω) : (∑ ω, (p ω).toReal) = 1 := by
  have hsum : (∑ ω, p ω) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun ω _ => p.apply_ne_top ω), hsum]
  norm_num

open scoped Classical in
theorem finite_pmf_event_toReal (p : PMF Ω) (C : Ω → Prop) :
    (p.toOuterMeasure {ω | C ω}).toReal = ∑ ω, if C ω then (p ω).toReal else 0 := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype]
  have hfinite (ω : Ω) : Set.indicator {ω | C ω} (fun ω => p ω) ω ≠ ⊤ := by
    by_cases h : C ω <;> simp [Set.indicator, h, p.apply_ne_top]
  rw [ENNReal.toReal_sum (fun ω _ => hfinite ω)]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : C ω <;> simp [Set.indicator, h]

end PMFReal

section Moments

variable {σ τ K κ : Type*} [Field K] [Fintype K]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ]

open scoped Classical in
theorem algebraicGraph_edge_weight (d : ℕ) (u : σ → K) (v : τ → K) :
    (∑ p : κ → restrictTotalDegree (σ ⊕ τ) K d,
      if (algebraicGraph d p).Adj (.inl u) (.inr v) then
        (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d) p).toReal else 0) =
      ((Fintype.card K : ℝ) ^ Fintype.card κ)⁻¹ := by
  have h := congrArg ENNReal.toReal (algebraicGraph_edge_probability (κ := κ) d u v)
  rw [finite_pmf_event_toReal] at h
  simpa using h

open scoped Classical in
theorem algebraicGraph_two_edge_weight (d : ℕ) (hd : 1 ≤ d)
    (u v : (σ → K) × (τ → K)) (hne : u ≠ v) :
    (∑ p : κ → restrictTotalDegree (σ ⊕ τ) K d,
      if (algebraicGraph d p).Adj (.inl u.1) (.inr u.2) ∧
          (algebraicGraph d p).Adj (.inl v.1) (.inr v.2) then
        (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d) p).toReal else 0) =
      (((Fintype.card K : ℝ) ^ Fintype.card κ)⁻¹) ^ 2 := by
  classical
  have hx : Function.Injective (![u, v] : Fin 2 → (σ → K) × (τ → K)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h := congrArg ENNReal.toReal
    (algebraicGraph_edges_probability (κ := κ) ![u, v] hx d (by simpa using hd))
  rw [finite_pmf_event_toReal] at h
  simpa [Fin.forall_fin_two, pow_mul] using h

open scoped Classical in
theorem algebraicGraph_joint_edge_weight (d : ℕ) (hd : 1 ≤ d)
    (u v : (σ → K) × (τ → K)) :
    (∑ p : κ → restrictTotalDegree (σ ⊕ τ) K d,
      if (algebraicGraph d p).Adj (.inl u.1) (.inr u.2) ∧
          (algebraicGraph d p).Adj (.inl v.1) (.inr v.2) then
        (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d) p).toReal else 0) =
      if u = v then ((Fintype.card K : ℝ) ^ Fintype.card κ)⁻¹
      else (((Fintype.card K : ℝ) ^ Fintype.card κ)⁻¹) ^ 2 := by
  classical
  by_cases h : u = v
  · subst v
    simpa using algebraicGraph_edge_weight (κ := κ) d u.1 u.2
  · rw [if_neg h]
    exact algebraicGraph_two_edge_weight d hd u v h

open scoped Classical in
theorem algebraicGraph_edge_count_real (d : ℕ)
    (p : κ → restrictTotalDegree (σ ⊕ τ) K d) :
    ((algebraicGraph d p).edgeFinset.card : ℝ) =
      ∑ uv : (σ → K) × (τ → K),
        if (algebraicGraph d p).Adj (.inl uv.1) (.inr uv.2) then (1 : ℝ) else 0 := by
  rw [algebraicGraph_edge_count, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp [algebraicGraph]

/-- Expected edge count as a real number. -/
noncomputable def algebraicMean : ℝ :=
  (Fintype.card K : ℝ) ^ (Fintype.card σ + Fintype.card τ) /
    (Fintype.card K : ℝ) ^ Fintype.card κ

omit [DecidableEq σ] [DecidableEq τ] [DecidableEq κ] in
theorem algebraicMean_pos : 0 < algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ) := by
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  exact div_pos (pow_pos hq _) (pow_pos hq _)

open scoped Classical in
theorem algebraicGraph_variance (d : ℕ) (hd : 1 ≤ d) :
    (∑ p : κ → restrictTotalDegree (σ ⊕ τ) K d,
      (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d) p).toReal *
        (((algebraicGraph d p).edgeFinset.card : ℝ) -
          algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ)) ^ 2) =
      algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ) *
        (1 - ((Fintype.card K : ℝ) ^ Fintype.card κ)⁻¹) := by
  classical
  let w := fun p : κ → restrictTotalDegree (σ ⊕ τ) K d =>
    (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d) p).toReal
  let C := fun (p : κ → restrictTotalDegree (σ ⊕ τ) K d)
      (uv : (σ → K) × (τ → K)) =>
    (algebraicGraph d p).Adj (.inl uv.1) (.inr uv.2)
  have hvar := indicatorCount_variance w C
    (((Fintype.card K : ℝ) ^ Fintype.card κ)⁻¹)
    (finite_pmf_toReal_sum _) (fun uv => algebraicGraph_edge_weight d uv.1 uv.2)
    (fun u v => by
      have h := algebraicGraph_joint_edge_weight (κ := κ) d hd u v
      by_cases huv : u = v
      · simpa only [C, w, if_pos huv] using h
      · simpa only [C, w, if_neg huv] using h)
  have hmean : (Fintype.card ((σ → K) × (τ → K)) : ℝ) *
      ((Fintype.card K : ℝ) ^ Fintype.card κ)⁻¹ =
      algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ) := by
    simp [algebraicMean, pow_add, div_eq_mul_inv]
  dsimp [C] at hvar
  simp_rw [← algebraicGraph_edge_count_real] at hvar
  simpa only [hmean] using hvar

open scoped Classical in
/-- Pairwise independence gives variance at most the mean. -/
theorem algebraicGraph_variance_le (d : ℕ) (hd : 1 ≤ d) :
    (∑ p : κ → restrictTotalDegree (σ ⊕ τ) K d,
      (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d) p).toReal *
        (((algebraicGraph d p).edgeFinset.card : ℝ) -
          algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ)) ^ 2) ≤
      algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ) := by
  rw [algebraicGraph_variance d hd]
  apply mul_le_of_le_one_right algebraicMean_pos.le
  have hnonneg : 0 ≤ ((Fintype.card K : ℝ) ^ Fintype.card κ)⁻¹ := by positivity
  linarith

open scoped Classical in
/-- The probability of fewer than half the expected number of edges is at most
four divided by the expected number of edges. -/
theorem algebraicGraph_lower_tail (d : ℕ) (hd : 1 ≤ d) :
    (∑ p : κ → restrictTotalDegree (σ ⊕ τ) K d,
      if ((algebraicGraph d p).edgeFinset.card : ℝ) <
          algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ) / 2 then
        (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d) p).toReal else 0) ≤
      4 / algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ) := by
  apply finite_lower_tail
  · intro p
    exact ENNReal.toReal_nonneg
  · exact algebraicMean_pos
  · exact algebraicGraph_variance_le d hd

open scoped Classical in
/-- A family of coefficient choices whose excluded weight is small contains a
choice with at least half the expected number of edges. -/
theorem exists_good_algebraicGraph (d : ℕ) (hd : 1 ≤ d)
    (Good : (κ → restrictTotalDegree (σ ⊕ τ) K d) → Prop)
    (hbad : (∑ p : κ → restrictTotalDegree (σ ⊕ τ) K d,
      if ¬Good p then
        (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d) p).toReal else 0) +
      4 / algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ) < 1) :
    ∃ p : κ → restrictTotalDegree (σ ⊕ τ) K d, Good p ∧
      algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ) / 2 ≤
        ((algebraicGraph d p).edgeFinset.card : ℝ) := by
  apply exists_good_large_of_variance
    (fun p => (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d) p).toReal)
    (fun p => ((algebraicGraph d p).edgeFinset.card : ℝ)) _ Good
  · intro p
    exact ENNReal.toReal_nonneg
  · exact finite_pmf_toReal_sum _
  · exact algebraicMean_pos
  · exact algebraicGraph_variance_le d hd
  · exact hbad

end Moments

end Erdos571
