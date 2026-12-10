import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counts in independent finite sampling

`count A E ω` counts the successful tests in `A`, as a natural number. All
probabilities below are `P.real` for genuine probability measures. The lower
tail uses the MGF of a Bernoulli indicator at `-1`; the upper tail counts
witnesses of size `k`. Neither estimate needs identical marginal laws.

* For single-coordinate tests in the finite product `Measure.pi μ`, use
  `prob_pi_count_le_half` and `prob_pi_count_ge_le_choose`. The label type and
  distribution can both vary by coordinate (e.g. vertices and edges).
* `prob_block_count_le_half` uses a lower bound on the product of the coordinate
  probabilities; `prob_bounded_block_count_le_half` can instead use a size cap.
  `prob_prescribed_count_le_half` accepts PMFs and prescribed labels directly.
* Combine the resulting bad-event bounds with `exists_avoiding`. Disjointness
  matters *within* a block-count estimate, not *between* the bad events.
-/

namespace EG184.Sampling

open MeasureTheory ProbabilityTheory

noncomputable section

variable {ι Ω : Type*}

/-- Number of events indexed by `A` which occur at `ω`. -/
def count (A : Finset ι) (E : ι → Set Ω) (ω : Ω) : ℕ := by
  classical exact (A.filter fun i ↦ ω ∈ E i).card

/-- Count by a sum of real Bernoulli indicators. -/
theorem cast_count (A : Finset ι) (E : ι → Set Ω) (ω : Ω) :
    (count A E ω : ℝ) = (∑ i ∈ A, (E i).indicator (1 : Ω → ℝ)) ω := by
  classical simp [count, Set.indicator_apply, Finset.sum_apply]

@[simp] theorem count_univ_subtype (A : Finset ι) (E : ι → Set Ω) (ω : Ω) :
    count Finset.univ (fun i : A ↦ E i) ω = count A E ω := by
  classical
  simp only [count, Finset.card_filter]
  exact Finset.sum_coe_sort A (fun i ↦ if ω ∈ E i then 1 else 0)

section Tails

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : ι → Set Ω}

/-- The success count is measurable if its finitely many tests are measurable. -/
theorem measurable_count (A : Finset ι) (hE : ∀ i ∈ A, MeasurableSet (E i)) :
    Measurable (count A E) := by
  classical
  have h : count A E = fun ω ↦ ∑ i ∈ A, (E i).indicator (fun _ ↦ (1 : ℕ)) ω := by
    funext ω; simp [count, Set.indicator_apply]
  rw [h]
  exact Finset.measurable_fun_sum A (fun i hi ↦ measurable_const.indicator (hE i hi))

/-- Expected count; this identity does not require independence. -/
theorem integral_count (A : Finset ι) (hE : ∀ i ∈ A, MeasurableSet (E i)) :
    ∫ ω, (count A E ω : ℝ) ∂P = ∑ i ∈ A, P.real (E i) := by
  simp only [cast_count, Finset.sum_apply]
  rw [integral_finsetSum A (f := fun i ↦ (E i).indicator (1 : Ω → ℝ))
    (fun i hi ↦ (integrable_const (1 : ℝ)).indicator (hE i hi))]
  exact Finset.sum_congr rfl fun i hi ↦ integral_indicator_one (hE i hi)

omit [MeasurableSpace Ω] in
private theorem exp_mul_indicator (s : Set Ω) (t : ℝ) :
    (fun ω ↦ Real.exp (t * s.indicator (1 : Ω → ℝ) ω)) =
      fun ω ↦ 1 + s.indicator (fun _ ↦ Real.exp t - 1) ω := by
  funext ω
  by_cases h : ω ∈ s <;> simp [h]

private theorem integrable_exp_mul_indicator {s : Set Ω} (hs : MeasurableSet s) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * s.indicator (1 : Ω → ℝ) ω)) P := by
  rw [exp_mul_indicator]
  exact (integrable_const (1 : ℝ)).add ((integrable_const _).indicator hs)

private theorem mgf_indicator {s : Set Ω} (hs : MeasurableSet s) (t : ℝ) :
    mgf (s.indicator (1 : Ω → ℝ)) P t = 1 + P.real s * (Real.exp t - 1) := by
  rw [mgf, exp_mul_indicator, integral_add (integrable_const (1 : ℝ))
    ((integrable_const _).indicator hs), integral_indicator_const _ hs]
  simp

/-- If `m` is at most the expected count of independent successes, the probability
of at most `m/2` successes is at most `exp (-m/8)`. -/
theorem prob_count_le_half_of_le_mean (A : Finset ι) (hE : ∀ i, MeasurableSet (E i))
    (hI : iIndepSet E P) {m : ℝ} (hm : m ≤ ∑ i ∈ A, P.real (E i)) :
    P.real {ω | (count A E ω : ℝ) ≤ m / 2} ≤ Real.exp (-m / 8) := by
  let X (i : ι) : Ω → ℝ := (E i).indicator 1
  have hX (i : ι) : Measurable (X i) := measurable_const.indicator (hE i)
  have hind : iIndepFun X P := hI.iIndepFun_indicator
  have hInt := hind.integrable_exp_mul_sum (t := -1) hX (s := A)
    (fun i _ ↦ integrable_exp_mul_indicator (hE i) (-1))
  have hfac (i : ι) : mgf (X i) P (-1) ≤ Real.exp (-(5 / 8 : ℝ) * P.real (E i)) := by
    rw [show mgf (X i) P (-1) = _ from mgf_indicator (hE i) (-1)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have he : Real.exp (-1) - 1 ≤ -(5 / 8 : ℝ) := by linarith [Real.exp_neg_one_lt_d9]
    linarith [mul_le_mul_of_nonneg_left he (measureReal_nonneg (μ := P) (s := E i))]
  calc
    _ = P.real {ω | (∑ i ∈ A, X i) ω ≤ m / 2} := by simp only [cast_count, X]
    _ ≤ Real.exp (-(-1 : ℝ) * (m / 2)) * mgf (∑ i ∈ A, X i) P (-1) :=
      measure_le_le_exp_mul_mgf _ (by norm_num) hInt
    _ = Real.exp (m / 2) * ∏ i ∈ A, mgf (X i) P (-1) := by rw [hind.mgf_sum hX]; simp
    _ ≤ Real.exp (m / 2) * ∏ i ∈ A, Real.exp (-(5 / 8 : ℝ) * P.real (E i)) :=
      mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ ↦ mgf_nonneg) (fun i _ ↦ hfac i))
        (Real.exp_pos _).le
    _ = Real.exp (m / 2 + -(5 / 8 : ℝ) * ∑ i ∈ A, P.real (E i)) := by
      rw [Finset.mul_sum, Real.exp_add, Real.exp_sum]
    _ ≤ Real.exp (-m / 8) := Real.exp_le_exp.mpr (by linarith)

/-- Lower tail when all the success probabilities in `A` are at least `p`. -/
theorem prob_count_le_half (A : Finset ι) (hE : ∀ i, MeasurableSet (E i))
    (hI : iIndepSet E P) {p : ℝ} (hp : ∀ i ∈ A, p ≤ P.real (E i)) :
    P.real {ω | (count A E ω : ℝ) ≤ p * A.card / 2} ≤ Real.exp (-(p * A.card) / 8) := by
  apply prob_count_le_half_of_le_mean A hE hI
  simpa [mul_comm] using Finset.sum_le_sum hp

/-- A success count of at least `k` has a `k`-subset of successful trials as witness.
This form retains the individual success probabilities. -/
theorem prob_count_ge_le_sum_prod (A : Finset ι) (k : ℕ) (hI : iIndepSet E P) :
    P.real {ω | k ≤ count A E ω} ≤ ∑ t ∈ A.powersetCard k, ∏ i ∈ t, P.real (E i) := by
  classical
  have hsub : {ω | k ≤ count A E ω} ⊆ ⋃ t ∈ A.powersetCard k, ⋂ i ∈ t, E i := by
    intro ω hω
    obtain ⟨t, ht, htk⟩ := Finset.exists_subset_card_eq (s := A.filter fun i ↦ ω ∈ E i) hω
    simp only [Set.mem_iUnion, Set.mem_iInter, Finset.mem_powersetCard, exists_prop]
    exact ⟨t, ⟨ht.trans (Finset.filter_subset _ _), htk⟩,
      fun i hi ↦ (Finset.mem_filter.1 (ht hi)).2⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [measureReal_def, hI.meas_biInter, ENNReal.toReal_prod]

/-- Binomial upper bound for at least `k` successes of individual probability at most `p`.
Includes `k = 0` and `k > A.card`. -/
theorem prob_count_ge_le_choose (A : Finset ι) (k : ℕ) (hI : iIndepSet E P)
    {p : ℝ} (hp : ∀ i ∈ A, P.real (E i) ≤ p) :
    P.real {ω | k ≤ count A E ω} ≤ (A.card.choose k : ℝ) * p ^ k := by
  refine (prob_count_ge_le_sum_prod A k hI).trans ?_
  calc
    _ ≤ ∑ _t ∈ A.powersetCard k, p ^ k := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      obtain ⟨htA, htk⟩ := Finset.mem_powersetCard.1 ht
      rw [← htk, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ ↦ measureReal_nonneg) (fun i hi ↦ hp i (htA hi))
    _ = _ := by simp [Finset.card_powersetCard]

/-- Convert the binomial witness bound to its usual exponential-base form. -/
theorem choose_mul_pow_le (n k : ℕ) (hk : 0 < k) {p : ℝ} (hp : 0 ≤ p) :
    (n.choose k : ℝ) * p ^ k ≤ (Real.exp 1 * n * p / k) ^ k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  calc
    _ ≤ ((n : ℝ) ^ k / k.factorial) * p ^ k :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k n) (pow_nonneg hp k)
    _ = ((n : ℝ) * p / k) ^ k * ((k : ℝ) ^ k / k.factorial) := by
      rw [← mul_div_assoc, ← mul_pow, div_mul_cancel₀ _ hk', mul_pow]; ring
    _ ≤ ((n : ℝ) * p / k) ^ k * Real.exp k :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp k (Nat.cast_nonneg _) k)
        (by positivity)
    _ = _ := by rw [← Real.exp_one_pow, ← mul_pow]; congr 1; ring

/-- Exponential-base upper tail; `p` is any nonnegative upper bound on the marginals. -/
theorem prob_count_ge_le_pow (A : Finset ι) (k : ℕ) (hk : 0 < k) (hI : iIndepSet E P)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp : ∀ i ∈ A, P.real (E i) ≤ p) :
    P.real {ω | k ≤ count A E ω} ≤ (Real.exp 1 * A.card * p / k) ^ k :=
  (prob_count_ge_le_choose A k hI hp).trans (choose_mul_pow_le _ _ hk hp₀)

end Tails

section Products

variable {V : Type*} {L : V → Type*}

/-- The assignment's label at every coordinate in `B` belongs to the corresponding
allowed set. Singletons prescribe a color; an empty block always succeeds. -/
def blockEvent (B : Finset V) (S : (v : V) → Set (L v)) : Set ((v : V) → L v) :=
  (B : Set V).pi S

@[simp] theorem mem_blockEvent {B : Finset V} {S : (v : V) → Set (L v)} {ω : (v : V) → L v} :
    ω ∈ blockEvent B S ↔ ∀ v ∈ B, ω v ∈ S v := Iff.rfl

@[simp] theorem blockEvent_singleton (v : V) (U : (v : V) → Set (L v)) :
    blockEvent {v} U = {ω | ω v ∈ U v} := by ext; simp

variable [∀ v, MeasurableSpace (L v)]

theorem measurableSet_blockEvent {B : Finset V} {S : (v : V) → Set (L v)}
    (hS : ∀ v ∈ B, MeasurableSet (S v)) : MeasurableSet (blockEvent B S) :=
  MeasurableSet.pi B.finite_toSet.countable hS

variable [Fintype V] (μ : (v : V) → Measure (L v)) [∀ v, IsProbabilityMeasure (μ v)]

/-- Single block probability in a finite product with arbitrary coordinate laws. -/
theorem prob_blockEvent (B : Finset V) (S : (v : V) → Set (L v)) :
    (Measure.pi μ).real (blockEvent B S) = ∏ v ∈ B, (μ v).real (S v) := by
  simp only [measureReal_def, blockEvent, Measure.pi_pi_finset, ENNReal.toReal_prod]

/-- Tests on disjoint blocks are mutually independent. The allowed set may depend
on the test as well as the coordinate. -/
theorem iIndepSet_blockEvent {B : ι → Finset V} {S : ι → (v : V) → Set (L v)}
    (hd : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hS : ∀ i, ∀ v ∈ B i, MeasurableSet (S i v)) :
    iIndepSet (fun i ↦ blockEvent (B i) (S i)) (Measure.pi μ) := by
  classical
  refine (iIndepSet_iff_meas_biInter (fun i ↦ measurableSet_blockEvent (hS i))).2 fun t ↦ ?_
  -- Combine all coordinate restrictions from the trials in `t` into one box.
  let D (v : V) : Set (L v) := {x | ∀ j ∈ t, v ∈ B j → x ∈ S j v}
  have hD (i : ι) (hi : i ∈ t) (v : V) (hv : v ∈ B i) : D v = S i v := by
    ext x
    refine ⟨fun hx ↦ hx i hi hv, fun hx j _ hjv ↦ ?_⟩
    by_cases hij : i = j
    · simpa [← hij] using hx
    · exact (Finset.disjoint_left.1 (hd hij) hv hjv).elim
  have box : (⋂ i ∈ t, blockEvent (B i) (S i)) = blockEvent (t.biUnion B) D := by
    ext ω
    simp only [Set.mem_iInter, mem_blockEvent]
    constructor
    · intro h v _ j hj hvj
      exact h j hj v hvj
    · intro h i hi v hv
      exact (h v (Finset.mem_biUnion.2 ⟨i, hi, hv⟩)) i hi hv
  rw [box, blockEvent, Measure.pi_pi_finset, Finset.prod_biUnion (hd.set_pairwise (↑t : Set ι))]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [blockEvent, Measure.pi_pi_finset]
  exact Finset.prod_congr rfl fun v hv ↦ congrArg (μ v) (hD i hi v hv)

variable {B : ι → Finset V} {S : ι → (v : V) → Set (L v)}

/-- Local version: only the blocks counted by `A` must be disjoint. -/
theorem iIndepSet_blockEvent_on (A : Finset ι) (hd : (A : Set ι).PairwiseDisjoint B)
    (hS : ∀ i ∈ A, ∀ v ∈ B i, MeasurableSet (S i v)) :
    iIndepSet (fun i : A ↦ blockEvent (B i) (S i)) (Measure.pi μ) :=
  iIndepSet_blockEvent μ (fun i j hij ↦ hd i.2 j.2 (fun e ↦ hij (Subtype.ext e)))
    (fun i ↦ hS i i.2)

/-- Half-mean lower tail for disjoint block tests, given a common lower bound on
their success probabilities. There is no constraint on coordinates outside the blocks. -/
theorem prob_block_count_le_half (A : Finset ι) (hd : (A : Set ι).PairwiseDisjoint B)
    (hS : ∀ i ∈ A, ∀ v ∈ B i, MeasurableSet (S i v)) {p : ℝ}
    (hp : ∀ i ∈ A, p ≤ ∏ v ∈ B i, (μ v).real (S i v)) :
    (Measure.pi μ).real {ω | (count A (fun i ↦ blockEvent (B i) (S i)) ω : ℝ) ≤
        p * A.card / 2} ≤ Real.exp (-(p * A.card) / 8) := by
  have hi := iIndepSet_blockEvent_on μ A hd hS
  have hp' (i : A) : p ≤ (Measure.pi μ).real (blockEvent (B i) (S i)) := by
    rw [prob_blockEvent]; exact hp i i.2
  simpa only [count_univ_subtype A (fun i ↦ blockEvent (B i) (S i)), Finset.card_univ,
    Fintype.card_coe] using prob_count_le_half Finset.univ
      (fun i : A ↦ measurableSet_blockEvent (hS i i.2)) hi (fun i _ ↦ hp' i)

/-- A cap `d` on each block size and probability at least `r` per coordinate
suffice to use `r ^ d` as a lower bound on the block probability. -/
theorem prob_bounded_block_count_le_half (A : Finset ι) (hd : (A : Set ι).PairwiseDisjoint B)
    (hS : ∀ i ∈ A, ∀ v ∈ B i, MeasurableSet (S i v)) {d : ℕ} {r : ℝ}
    (hsize : ∀ i ∈ A, (B i).card ≤ d) (hr : r ∈ Set.Icc 0 1)
    (hprob : ∀ i ∈ A, ∀ v ∈ B i, r ≤ (μ v).real (S i v)) :
    (Measure.pi μ).real {ω | (count A (fun i ↦ blockEvent (B i) (S i)) ω : ℝ) ≤
        r ^ d * A.card / 2} ≤ Real.exp (-(r ^ d * A.card) / 8) := by
  apply prob_block_count_le_half μ A hd hS
  intro i hi
  refine (pow_le_pow_of_le_one hr.1 hr.2 (hsize i hi)).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ ↦ hr.1) (hprob i hi)

/-- Witness upper bound for disjoint block tests. -/
theorem prob_block_count_ge_le_choose (A : Finset ι) (k : ℕ)
    (hd : (A : Set ι).PairwiseDisjoint B) (hS : ∀ i ∈ A, ∀ v ∈ B i, MeasurableSet (S i v)) {p : ℝ}
    (hp : ∀ i ∈ A, (∏ v ∈ B i, (μ v).real (S i v)) ≤ p) :
    (Measure.pi μ).real {ω | k ≤ count A (fun i ↦ blockEvent (B i) (S i)) ω}
      ≤ (A.card.choose k : ℝ) * p ^ k := by
  have hi := iIndepSet_blockEvent_on μ A hd hS
  have hp' (i : A) : (Measure.pi μ).real (blockEvent (B i) (S i)) ≤ p := by
    rw [prob_blockEvent]; exact hp i i.2
  simpa only [count_univ_subtype A (fun i ↦ blockEvent (B i) (S i)), Finset.card_univ,
    Fintype.card_coe] using prob_count_ge_le_choose Finset.univ k hi (fun i _ ↦ hp' i)

/-- Coordinate lower tail in the independent product, with no independence proof
required from the caller. -/
theorem prob_pi_count_le_half (A : Finset V) (U : (v : V) → Set (L v))
    (hU : ∀ v ∈ A, MeasurableSet (U v)) {p : ℝ} (hp : ∀ v ∈ A, p ≤ (μ v).real (U v)) :
    (Measure.pi μ).real {ω | (count A (fun v ↦ {x | x v ∈ U v}) ω : ℝ) ≤ p * A.card / 2}
      ≤ Real.exp (-(p * A.card) / 8) := by
  simpa only [blockEvent_singleton] using prob_block_count_le_half μ A (B := fun i ↦ {i})
    (S := fun _ ↦ U) (fun _ _ _ _ hij ↦ by simpa using hij)
    (by simpa using hU) (by simpa using hp)

/-- Coordinate upper tail in the independent product. -/
theorem prob_pi_count_ge_le_choose (A : Finset V) (U : (v : V) → Set (L v)) (k : ℕ)
    (hU : ∀ v ∈ A, MeasurableSet (U v)) {p : ℝ} (hp : ∀ v ∈ A, (μ v).real (U v) ≤ p) :
    (Measure.pi μ).real {ω | k ≤ count A (fun v ↦ {x | x v ∈ U v}) ω}
      ≤ (A.card.choose k : ℝ) * p ^ k := by
  simpa only [blockEvent_singleton] using prob_block_count_ge_le_choose μ A k (B := fun i ↦ {i})
    (S := fun _ ↦ U) (fun _ _ _ _ hij ↦ by simpa using hij)
    (by simpa using hU) (by simpa using hp)

/-- Product law for assignments of independently sampled labels, one PMF per coordinate.
For example take `L v = Fin q` and give the weights with `PMF.ofFintype`. -/
abbrev labelLaw (w : (v : V) → PMF (L v)) : Measure ((v : V) → L v) :=
  Measure.pi fun v ↦ (w v).toMeasure

variable [∀ v, MeasurableSingletonClass (L v)]

/-- Probability of a prescribed labeling on one block, in terms of PMF masses. -/
theorem prob_prescribed_block (w : (v : V) → PMF (L v)) (B : Finset V) (a : (v : V) → L v) :
    (labelLaw w).real {x | ∀ v ∈ B, x v = a v} = ∏ v ∈ B, (w v (a v)).toReal := by
  change (labelLaw w).real (blockEvent B (fun v ↦ {a v})) = _
  rw [labelLaw, prob_blockEvent]
  exact Finset.prod_congr rfl fun v _ ↦ congrArg ENNReal.toReal
    ((w v).toMeasure_apply_singleton (a v) (measurableSet_singleton _))

/-- Prescribed (possibly different) labels in pairwise disjoint blocks of coordinates.
Only the product of the masses for each tested block has to be bounded below. -/
theorem prob_prescribed_count_le_half (w : (v : V) → PMF (L v)) (A : Finset ι)
    (hd : (A : Set ι).PairwiseDisjoint B) (a : ι → (v : V) → L v) {p₀ : ℝ}
    (hp : ∀ i ∈ A, p₀ ≤ ∏ v ∈ B i, (w v (a i v)).toReal) :
    (labelLaw w).real {ω | (count A (fun i ↦ {x | ∀ v ∈ B i, x v = a i v}) ω : ℝ) ≤
        p₀ * A.card / 2} ≤ Real.exp (-(p₀ * A.card) / 8) := by
  apply prob_block_count_le_half (fun v ↦ (w v).toMeasure) A hd (S := fun i v ↦ {a i v})
    (fun _ _ _ _ ↦ measurableSet_singleton _)
  intro i hi
  rw [← prob_blockEvent]
  exact (hp i hi).trans_eq (prob_prescribed_block w (B i) (a i)).symm

end Products

section UnionBound

variable [MeasurableSpace Ω] (P : Measure Ω)

/-- Union bound from individual real-valued failure budgets. -/
theorem prob_any_bad_le (T : Finset ι) (bad : ι → Set Ω) {b : ι → ℝ}
    (hb : ∀ j ∈ T, P.real (bad j) ≤ b j) :
    P.real (⋃ j ∈ T, bad j) ≤ ∑ j ∈ T, b j :=
  (measureReal_biUnion_finset_le T bad).trans (Finset.sum_le_sum hb)

variable [IsProbabilityMeasure P]

/-- Probability that every test passes, with no independence between tests required. -/
theorem prob_all_good_ge (T : Finset ι) (bad : ι → Set Ω) {b : ι → ℝ}
    (hb : ∀ j ∈ T, P.real (bad j) ≤ b j) :
    1 - ∑ j ∈ T, b j ≤ P.real {ω | ∀ j ∈ T, ω ∉ bad j} := by
  let U := ⋃ j ∈ T, bad j
  have hc : Uᶜ = {ω | ∀ j ∈ T, ω ∉ bad j} := by ext ω; simp [U]
  have hu : 1 ≤ P.real U + P.real Uᶜ := by
    simpa only [Set.union_compl_self, probReal_univ] using measureReal_union_le (μ := P) U Uᶜ
  have hb' : P.real U ≤ ∑ j ∈ T, b j := prob_any_bad_le P T bad hb
  rw [← hc]; linarith

/-- A total failure budget strictly less than one gives a single simultaneous good
assignment. In particular, one may use `P := labelLaw w` even when different bad
events inspect overlapping sets of coordinates. -/
theorem exists_avoiding (T : Finset ι) (bad : ι → Set Ω) {b : ι → ℝ}
    (hb : ∀ j ∈ T, P.real (bad j) ≤ b j) (hsum : ∑ j ∈ T, b j < 1) :
    ∃ ω, ∀ j ∈ T, ω ∉ bad j :=
  nonempty_of_measureReal_ne_zero ((sub_pos.mpr hsum).trans_le (prob_all_good_ge P T bad hb)).ne'

end UnionBound

end

end EG184.Sampling
