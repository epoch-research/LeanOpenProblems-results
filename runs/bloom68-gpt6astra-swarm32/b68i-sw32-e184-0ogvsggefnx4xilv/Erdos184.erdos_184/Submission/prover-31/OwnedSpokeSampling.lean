import Submission.BernoulliConcentration

/-!
# Finite existence of inexpensive owned-spoke pools

The random experiment is used only to prove a deterministic finite existence
statement. Neighbour sets are arbitrary finite sets; no graph orientation or
independence between different pools is assumed. Failure is the actual strict
cardinality inequality on the intersection with the chosen pool.

This is supporting material for a candidate global decomposition argument, not
a proof of the Erdős–Gallai conjecture.
-/

open scoped BigOperators
open BernoulliVariance

namespace OwnedSpokeSampling

noncomputable section

/-- A finite Bernoulli average has an outcome no larger than its expectation.
The function may have either sign, and `q = 0`, `q = 1`, and `n = 0` are allowed.
The proof recursively chooses the smaller of the two conditional averages. -/
theorem exists_le_expect (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (f : Cube n → ℝ) : ∃ w, f w ≤ expect q f := by
  induction n with
  | zero => exact ⟨Fin.elim0, le_rfl⟩
  | succ n ih =>
      obtain ⟨w₀, hw₀⟩ := ih (fun w => f (Fin.cons false w))
      obtain ⟨w₁, hw₁⟩ := ih (fun w => f (Fin.cons true w))
      rcases le_total
          (expect q (fun w => f (Fin.cons false w)))
          (expect q (fun w => f (Fin.cons true w))) with h | h
      · refine ⟨Fin.cons false w₀, hw₀.trans ?_⟩
        rw [expect_succ]
        have hm := mul_nonneg hq0 (sub_nonneg.mpr h)
        nlinarith only [hm]
      · refine ⟨Fin.cons true w₁, hw₁.trans ?_⟩
        rw [expect_succ]
        have hm := mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr h)
        nlinarith only [hm]

/-- The actual subset of coordinates selected by a Boolean outcome. -/
def selected {n : ℕ} (w : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => w i)

@[simp] theorem mem_selected {n : ℕ} (w : Cube n) (i : Fin n) :
    i ∈ selected w ↔ w i = true := by
  simp [selected]

/-- Intersecting with the selected pool really is filtering by the outcome. -/
theorem inter_selected_eq_filter {n : ℕ} (s : Finset (Fin n)) (w : Cube n) :
    s ∩ selected w = s.filter (fun i => w i) := by
  ext i
  simp [selected]

/-- The concrete intersection cardinality is exactly the count used by Chernoff. -/
@[simp] theorem card_inter_selected {n : ℕ} (s : Finset (Fin n)) (w : Cube n) :
    (s ∩ selected w).card = BernoulliConcentration.countOn s w := by
  rw [inter_selected_eq_filter, BernoulliConcentration.countOn_eq_card_filter]

@[simp] theorem card_selected {n : ℕ} (w : Cube n) :
    (selected w).card = BernoulliConcentration.count w := by
  simpa only [Finset.univ_inter, BernoulliConcentration.countOn_univ] using
    card_inter_selected Finset.univ w

/-- The expected size of the concrete pool, for every real formal parameter. -/
@[simp] theorem expect_card_selected (q : ℝ) (n : ℕ) :
    expect q (fun w : Cube n => ((selected w).card : ℝ)) = q * n := by
  simp only [card_selected, BernoulliConcentration.expect_count]

open scoped Classical in
/-- Exact expected weighted cost of a filtered owner set. This algebraic
identity needs no signs on the weights or on the formal parameter. -/
theorem expect_sum_filter (q : ℝ) {n : ℕ} {α : Type*}
    (A : Finset α) (d : α → ℝ) (E : α → Cube n → Prop) :
    expect q (fun w => ∑ u ∈ A.filter (fun u => E u w), d u) =
      ∑ u ∈ A, d u * BernoulliConcentration.prob q (E u) := by
  calc
    _ = expect q (fun w => ∑ u ∈ A, d u * (if E u w then 1 else 0)) := by
      apply expect_congr q
      intro w
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u _
      split_ifs <;> simp
    _ = _ := by
      rw [expect_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [expect_const_mul]
      rfl

/-- Strict failure below any threshold at most half the mean. No positivity
assumption on the threshold or the mean is required. -/
theorem prob_countOn_lt_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (s : Finset (Fin n)) (r : ℝ) (hmean : 2 * r ≤ q * s.card) :
    BernoulliConcentration.prob q
        (fun w : Cube n => (BernoulliConcentration.countOn s w : ℝ) < r) ≤
      Real.exp (-(q * s.card) / 8) := by
  refine (BernoulliConcentration.prob_mono q hq0 hq1
    (B := fun w => (BernoulliConcentration.countOn s w : ℝ) ≤ (q * s.card) / 2)
    (fun w hw => ?_)).trans (BernoulliConcentration.countOn_le_half q hq0 hq1 s)
  linarith

open scoped Classical in
/-- Chernoff pays the actual weighted bad-owner cost, not an abstract surrogate.
Owner types need not be finite: only the charged owner set must be finite. -/
theorem expect_badCost_selected_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} {α : Type*} (A : Finset α) (N : α → Finset (Fin n))
    (r : ℝ) (d : α → ℝ) (hd : ∀ u ∈ A, 0 ≤ d u)
    (hmean : ∀ u ∈ A, 2 * r ≤ q * (N u).card) :
    expect q (fun w : Cube n =>
        ∑ u ∈ A.filter (fun u => ((N u ∩ selected w).card : ℝ) < r), d u) ≤
      ∑ u ∈ A, d u * Real.exp (-(q * (N u).card) / 8) := by
  rw [expect_sum_filter]
  apply Finset.sum_le_sum
  intro u hu
  apply mul_le_mul_of_nonneg_left _ (hd u hu)
  simpa only [card_inter_selected] using
    prob_countOn_lt_le q hq0 hq1 (N u) r (hmean u hu)

open scoped Classical in
/-- A deterministic one-pool bound on `Fin n`. The conclusion involves only
actual finite sets and their cardinalities, with no probability or expectation.
The owner set is allowed to be empty, and no condition on its size is needed. -/
theorem exists_pool_fin (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} {α : Type*} (A : Finset α) (N : α → Finset (Fin n))
    (r W : ℝ) (hW : 0 ≤ W) (d : α → ℝ) (hd : ∀ u ∈ A, 0 ≤ d u)
    (hmean : ∀ u ∈ A, 2 * r ≤ q * (N u).card) :
    ∃ U : Finset (Fin n),
      W * (U.card : ℝ) +
          ∑ u ∈ A.filter (fun u => ((N u ∩ U).card : ℝ) < r), d u ≤
        (n : ℝ) * (W * q) +
          ∑ u ∈ A, d u * Real.exp (-(q * (N u).card) / 8) := by
  obtain ⟨w, hw⟩ := exists_le_expect q hq0 hq1
    (fun w : Cube n => W * ((selected w).card : ℝ) +
      ∑ u ∈ A.filter (fun u => ((N u ∩ selected w).card : ℝ) < r), d u)
  refine ⟨selected w, hw.trans ?_⟩
  rw [expect_add, expect_const_mul]
  calc
    _ ≤ W * (q * n) + ∑ u ∈ A, d u * Real.exp (-(q * (N u).card) / 8) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (le_of_eq (expect_card_selected q n)) hW)
        (expect_badCost_selected_le q hq0 hq1 A N r d hd hmean)
    _ = _ := by ring

/-- Transporting a pool along an equivalence preserves the cardinality of
its intersection with every neighbour set. This is an identity, not an extra
hypothesis imposed on the sampling theorem. -/
theorem card_inter_map_equiv {V T : Type*} [DecidableEq V] [DecidableEq T]
    (e : V ≃ T) (s : Finset V) (t : Finset T) :
    (s ∩ t.map e.symm.toEmbedding).card = (s.map e.toEmbedding ∩ t).card := by
  have hmap : (s ∩ t.map e.symm.toEmbedding).map e.toEmbedding =
      s.map e.toEmbedding ∩ t := by
    ext x
    simp
  rw [← hmap, Finset.card_map]

open scoped Classical in
/-- The one-pool existence theorem on an arbitrary finite vertex type.
Only the vertex coordinates are reindexed through `Fintype.equivFin`; owner
sets and weights are left untouched. In particular, no nonempty-type
assumption, cardinality-transport assumption, or probabilistic hypothesis
occurs in the statement. -/
theorem exists_pool {V : Type*} [Fintype V] [DecidableEq V] {α : Type*}
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (A : Finset α) (N : α → Finset V)
    (r W : ℝ) (hW : 0 ≤ W) (d : α → ℝ) (hd : ∀ u ∈ A, 0 ≤ d u)
    (hmean : ∀ u ∈ A, 2 * r ≤ q * (N u).card) :
    ∃ U : Finset V,
      W * (U.card : ℝ) +
          ∑ u ∈ A.filter (fun u => ((N u ∩ U).card : ℝ) < r), d u ≤
        (Fintype.card V : ℝ) * (W * q) +
          ∑ u ∈ A, d u * Real.exp (-(q * (N u).card) / 8) := by
  let e := Fintype.equivFin V
  obtain ⟨U, hU⟩ := exists_pool_fin q hq0 hq1 A
    (fun u => (N u).map e.toEmbedding) r W hW d hd
    (fun u hu => by simpa only [Finset.card_map] using hmean u hu)
  refine ⟨U.map e.symm.toEmbedding, ?_⟩
  simpa only [Finset.card_map, card_inter_map_equiv e] using hU

open scoped Classical in
/-- Natural-threshold version with an actual natural cardinality comparison. -/
theorem exists_pool_nat {V : Type*} [Fintype V] [DecidableEq V] {α : Type*}
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (A : Finset α) (N : α → Finset V)
    (r : ℕ) (W : ℝ) (hW : 0 ≤ W) (d : α → ℝ) (hd : ∀ u ∈ A, 0 ≤ d u)
    (hmean : ∀ u ∈ A, 2 * (r : ℝ) ≤ q * (N u).card) :
    ∃ U : Finset V,
      W * (U.card : ℝ) + ∑ u ∈ A.filter (fun u => (N u ∩ U).card < r), d u ≤
        (Fintype.card V : ℝ) * (W * q) +
          ∑ u ∈ A, d u * Real.exp (-(q * (N u).card) / 8) := by
  simpa only [Nat.cast_lt] using exists_pool q hq0 hq1 A N (r : ℝ) W hW d hd hmean

end

end OwnedSpokeSampling
