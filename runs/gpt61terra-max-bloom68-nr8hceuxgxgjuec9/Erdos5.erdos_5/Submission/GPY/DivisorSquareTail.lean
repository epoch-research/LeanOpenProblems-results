import Submission.GPY.DivisorHarmonic

/-!
# A summable squarefree divisor majorant

For each fixed `A`, the multiplicity `A^ω(q)/q²` over squarefree integers
is summable, and its tails tend to zero.  This is an elementary ingredient
for controlling large-prime collisions in Gallagher's singular-series mean;
it does not by itself prove that mean.
-/

open Finset Filter
open scoped BigOperators ArithmeticFunction.omega Topology

namespace GPY.DivisorSquareTail

open GPY.DivisorHarmonic

/-- Reciprocal-square sum over factor tuples is a power of a one-variable
reciprocal-square sum. -/
theorem sum_box_reciprocal_square (A Y : ℕ) :
    (∑ f ∈ boxTuples A Y, 1 / (tupleProduct f : ℝ) ^ 2) =
      (∑ n ∈ Finset.Icc 1 Y, 1 / (n : ℝ) ^ 2) ^ A := by
  classical
  rw [Finset.sum_pow']
  apply Finset.sum_congr rfl
  intro f hf
  simp [tupleProduct, Nat.cast_prod, ← Finset.prod_pow, Finset.prod_inv_distrib]

/-- Squarefree multiplicity majorized by the reciprocal-square box product. -/
theorem sum_squarefree_factorWeight_le_square (A Y : ℕ) :
    (∑ q ∈ (Finset.Icc 1 Y).filter Squarefree,
      (((A ^ ω q : ℕ) : ℝ) / (q : ℝ) ^ 2)) ≤
      (∑ n ∈ Finset.Icc 1 Y, 1 / (n : ℝ) ^ 2) ^ A := by
  classical
  let T := (Finset.Icc 1 Y).filter Squarefree
  let B := boxTuples A Y
  let P : (Fin A → ℕ) → ℕ := tupleProduct
  let w : (Fin A → ℕ) → ℝ := fun f => 1 / (P f : ℝ) ^ 2
  have hfiber (q : ℕ) (hq : q ∈ T) :
      (((A ^ ω q : ℕ) : ℝ) / (q : ℝ) ^ 2) =
        ∑ f ∈ B.filter (fun f => P f = q), w f := by
    have hq' := Finset.mem_filter.mp hq
    have hs : Squarefree q := hq'.2
    have he := factorTuples_eq_box_fiber A Y q hq'.1
    rw [← he]
    have hsum : (∑ f ∈ Nat.finMulAntidiag A q, w f) =
        ((Nat.finMulAntidiag A q).card : ℝ) * (1 / (q : ℝ) ^ 2) := by
      calc
        _ = ∑ _f ∈ Nat.finMulAntidiag A q, 1 / (q : ℝ) ^ 2 := by
          apply Finset.sum_congr rfl
          intro f hf
          have hp : tupleProduct f = q := (Nat.mem_finMulAntidiag.mp hf).1
          change 1 / (tupleProduct f : ℝ) ^ 2 = 1 / (q : ℝ) ^ 2
          rw [hp]
        _ = _ := by simp
    rw [hsum, Nat.card_finMulAntidiag_of_squarefree hs]
    ring
  have hmajor : (∑ f ∈ B.filter (fun f => P f ∈ T), w f) ≤ ∑ f ∈ B, w f := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro f hf hnot
    exact div_nonneg (by norm_num) (sq_nonneg _)
  calc
    _ = ∑ q ∈ T, ∑ f ∈ B.filter (fun f => P f = q), w f := by
      apply Finset.sum_congr rfl
      intro q hq
      exact hfiber q hq
    _ = ∑ f ∈ B.filter (fun f => P f ∈ T), w f :=
      Finset.sum_fiberwise_eq_sum_filter B T P w
    _ ≤ ∑ f ∈ B, w f := hmajor
    _ = _ := sum_box_reciprocal_square A Y

/-- The squarefree weight, set to zero away from squarefree moduli. -/
noncomputable def squareWeight (A q : ℕ) : ℝ :=
  if Squarefree q then (((A ^ ω q : ℕ) : ℝ) / (q : ℝ) ^ 2) else 0

theorem squareWeight_nonneg (A q : ℕ) : 0 ≤ squareWeight A q := by
  unfold squareWeight
  split_ifs <;> positivity

theorem squareWeight_zero (A : ℕ) : squareWeight A 0 = 0 := by
  simp [squareWeight]

/-- The squarefree multiplicity divided by `q²` is summable, uniformly in
the finite upper cutoff for fixed `A`. -/
theorem summable_squareWeight (A : ℕ) : Summable (squareWeight A) := by
  classical
  let f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2
  let C : ℝ := ∑' n, f n
  have hsum : Summable f := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hC : 0 ≤ C := tsum_nonneg (fun n => div_nonneg (by norm_num) (sq_nonneg _))
  apply summable_of_sum_range_le (squareWeight_nonneg A) (c := C ^ A)
  intro Y
  have hsub : (Finset.range Y).filter Squarefree ⊆ (Finset.Icc 1 Y).filter Squarefree := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hpos : 0 < q := Nat.pos_of_ne_zero hq'.2.ne_zero
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, (Finset.mem_range.mp hq'.1).le⟩, hq'.2⟩
  have hsumf : (∑ q ∈ Finset.range Y, squareWeight A q) =
      ∑ q ∈ (Finset.range Y).filter Squarefree,
        (((A ^ ω q : ℕ) : ℝ) / (q : ℝ) ^ 2) := by
    rw [Finset.sum_filter]
    rfl
  have hp : (∑ n ∈ Finset.Icc 1 Y, f n) ≤ C :=
    hsum.sum_le_tsum (Finset.Icc 1 Y) (fun n hn => div_nonneg (by norm_num) (sq_nonneg _))
  have hpos : 0 ≤ ∑ n ∈ Finset.Icc 1 Y, f n :=
    Finset.sum_nonneg (fun n hn => div_nonneg (by norm_num) (sq_nonneg _))
  rw [hsumf]
  calc
    _ ≤ ∑ q ∈ (Finset.Icc 1 Y).filter Squarefree,
        (((A ^ ω q : ℕ) : ℝ) / (q : ℝ) ^ 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro q hq hnot
      positivity
    _ ≤ (∑ n ∈ Finset.Icc 1 Y, 1 / (n : ℝ) ^ 2) ^ A :=
      sum_squarefree_factorWeight_le_square A Y
    _ ≤ C ^ A := pow_le_pow_left₀ hpos hp A

/-- Tail of the squarefree `q⁻²` majorant beyond `Y`. -/
noncomputable def squareTail (A Y : ℕ) : ℝ :=
  ∑' q : ℕ, if Y < q then squareWeight A q else 0

theorem squareTail_nonneg (A Y : ℕ) : 0 ≤ squareTail A Y := by
  unfold squareTail
  apply tsum_nonneg
  intro q
  split_ifs <;> simp [squareWeight_nonneg]

/-- All tails of the squarefree majorant tend to zero. -/
theorem tendsto_squareTail_zero (A : ℕ) :
    Tendsto (fun Y : ℕ => squareTail A Y) atTop (𝓝 0) := by
  have hs := summable_squareWeight A
  have hterm (q : ℕ) : Tendsto (fun Y : ℕ => if Y < q then squareWeight A q else 0)
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop q] with Y hY
    simp [not_lt_of_ge hY]
  have hdom : ∀ᶠ Y : ℕ in atTop, ∀ q : ℕ,
      ‖if Y < q then squareWeight A q else 0‖ ≤ squareWeight A q := by
    filter_upwards [] with Y q
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (squareWeight_nonneg A q),
      squareWeight_nonneg]
  have h := tendsto_tsum_of_dominated_convergence hs hterm hdom
  simpa [squareTail] using h

/-- Any finite tail is bounded by the vanishing infinite tail. -/
theorem finite_square_tail_le (A Y H : ℕ) :
    (∑ q ∈ (Finset.Ioc Y H).filter Squarefree,
      (((A ^ ω q : ℕ) : ℝ) / (q : ℝ) ^ 2)) ≤ squareTail A Y := by
  classical
  let g : ℕ → ℝ := fun q => if Y < q then squareWeight A q else 0
  have hs : Summable g := by
    have h := (summable_squareWeight A).indicator {q : ℕ | Y < q}
    exact h.congr (fun q => by simp [Set.indicator_apply, g])
  have hsum := hs.sum_le_tsum (Finset.Ioc Y H) (fun q hq => by
    dsimp [g]
    split_ifs <;> simp [squareWeight_nonneg])
  have heq : (∑ q ∈ Finset.Ioc Y H, g q) =
      ∑ q ∈ (Finset.Ioc Y H).filter Squarefree,
        (((A ^ ω q : ℕ) : ℝ) / (q : ℝ) ^ 2) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    have hYq := (Finset.mem_Ioc.mp hq).1
    simp [g, hYq, squareWeight]
  rw [heq] at hsum
  exact hsum

#print axioms sum_box_reciprocal_square
#print axioms sum_squarefree_factorWeight_le_square
#print axioms summable_squareWeight
#print axioms tendsto_squareTail_zero
#print axioms finite_square_tail_le

end GPY.DivisorSquareTail
