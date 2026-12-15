import Mathlib
import Submission.CollisionBounds

/-!
# Adaptive-block reductions for Erdős problem 478

This file contains conditional, kernel-checked reductions, not a proof of the
open factorial-residue asymptotic.  The discrepancy is counted entry by entry.
The duplicate error must therefore count repeated *new* values only: repetitions
of old values have already been included in the overlap count.

An upper bound `H` on block length alone does not control the number of blocks.
For example, singleton blocks of an injective word have zero duplicate error and
sum of squared discrepancies `O(q)`, which is `o(qH)` for every `H → ∞`, but
their image has density 1.  The sufficient criteria below instead use either
length-weighted square errors, or the actual number of blocks.
-/

open Finset Filter
open scoped Topology BigOperators

namespace Erdos478.BlockCriterion

/-- The one-step Euler error for the exponential on `[0,1]`. -/
theorem exp_neg_step_error {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.exp (-t) - (1 - t)| ≤ t ^ 2 := by
  have hn : ‖-t‖ ≤ (1 : ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg ht0] using ht1
  have h := Real.norm_exp_sub_one_sub_id_le hn
  have heq : Real.exp (-t) - (1 - t) = Real.exp (-t) - 1 - (-t) := by ring
  rw [heq]
  simpa [Real.norm_eq_abs, abs_of_nonneg ht0] using h

/--
A finite quantitative Euler estimate for a perturbed occupancy recurrence.
The total mass need not equal one and the initial value need not be zero.
-/
theorem recurrence_exp_error (a err u : ℕ → ℝ) :
    ∀ n : ℕ,
      (∀ j < n, 0 ≤ a j ∧ a j ≤ 1) →
      (∀ j < n, u (j + 1) = (1 - a j) * u j + a j - err j) →
      |u n - (1 - Real.exp (-(∑ j ∈ range n, a j)))| ≤
        |u 0| + ∑ j ∈ range n, (a j ^ 2 + |err j|) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hstep hrec
    have hstep' : ∀ j < n, 0 ≤ a j ∧ a j ≤ 1 :=
      fun j hj => hstep j (by omega)
    have hrec' : ∀ j < n, u (j + 1) = (1 - a j) * u j + a j - err j :=
      fun j hj => hrec j (by omega)
    have hprev := ih hstep' hrec'
    have han : 0 ≤ a n ∧ a n ≤ 1 := hstep n (by omega)
    have hsum : 0 ≤ ∑ j ∈ range n, a j :=
      Finset.sum_nonneg fun j hj => (hstep' j (Finset.mem_range.mp hj)).1
    have hexp0 : 0 ≤ Real.exp (-(∑ j ∈ range n, a j)) :=
      (Real.exp_pos _).le
    have hexp1 : Real.exp (-(∑ j ∈ range n, a j)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have hf0 : 0 ≤ 1 - a n := by linarith [han.2]
    have hf1 : 1 - a n ≤ 1 := by linarith [han.1]
    have hlocal := exp_neg_step_error han.1 han.2
    have hfactor : |(1 - a n) *
        (u n - (1 - Real.exp (-(∑ j ∈ range n, a j))))| ≤
        |u n - (1 - Real.exp (-(∑ j ∈ range n, a j)))| := by
      rw [abs_mul, abs_of_nonneg hf0]
      nlinarith [abs_nonneg (u n - (1 - Real.exp (-(∑ j ∈ range n, a j))))]
    have hlocal' : |Real.exp (-(∑ j ∈ range n, a j)) *
        (Real.exp (-a n) - (1 - a n))| ≤ a n ^ 2 := by
      rw [abs_mul, abs_of_nonneg hexp0]
      nlinarith [abs_nonneg (Real.exp (-a n) - (1 - a n)), sq_nonneg (a n)]
    have heq : u (n + 1) - (1 - Real.exp (-(∑ j ∈ range (n + 1), a j))) =
        (1 - a n) * (u n - (1 - Real.exp (-(∑ j ∈ range n, a j)))) +
          Real.exp (-(∑ j ∈ range n, a j)) *
            (Real.exp (-a n) - (1 - a n)) - err n := by
      rw [hrec n (by omega), Finset.sum_range_succ, neg_add, Real.exp_add]
      ring
    rw [heq, Finset.sum_range_succ]
    have habs := abs_sub
      ((1 - a n) * (u n - (1 - Real.exp (-(∑ j ∈ range n, a j)))) +
        Real.exp (-(∑ j ∈ range n, a j)) * (Real.exp (-a n) - (1 - a n)))
      (err n)
    have habs2 := abs_add_le
      ((1 - a n) * (u n - (1 - Real.exp (-(∑ j ∈ range n, a j)))))
      (Real.exp (-(∑ j ∈ range n, a j)) * (Real.exp (-a n) - (1 - a n)))
    linarith

/--
The finite Euler estimate gives a limit along an arbitrary filter.  No
nontriviality of the filter is required; the step sizes and errors may depend
on the filter parameter and on all earlier data.
-/
theorem tendsto_of_recurrence {ι : Type*} (l : Filter ι) (N : ι → ℕ)
    (a err u : ι → ℕ → ℝ) (μ : ℝ)
    (hstep : ∀ᶠ i in l, ∀ j < N i, 0 ≤ a i j ∧ a i j ≤ 1)
    (hrec : ∀ᶠ i in l, ∀ j < N i,
      u i (j + 1) = (1 - a i j) * u i j + a i j - err i j)
    (hstart : Tendsto (fun i => u i 0) l (𝓝 0))
    (htime : Tendsto (fun i => ∑ j ∈ range (N i), a i j) l (𝓝 μ))
    (hmesh : Tendsto (fun i => ∑ j ∈ range (N i), a i j ^ 2) l (𝓝 0))
    (herr : Tendsto (fun i => ∑ j ∈ range (N i), |err i j|) l (𝓝 0)) :
    Tendsto (fun i => u i (N i)) l (𝓝 (1 - Real.exp (-μ))) := by
  have hbound : Tendsto (fun i => |u i 0| +
      ∑ j ∈ range (N i), (a i j ^ 2 + |err i j|)) l (𝓝 0) := by
    have h := hstart.abs.add (hmesh.add herr)
    simpa only [abs_zero, add_zero, Finset.sum_add_distrib] using h
  have hdiff : Tendsto (fun i => u i (N i) -
      (1 - Real.exp (-(∑ j ∈ range (N i), a i j)))) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hbound
    filter_upwards [hstep, hrec] with i hi hr
    simpa only [Real.norm_eq_abs] using recurrence_exp_error (a i) (err i) (u i) (N i) hi hr
  have hcurve : Tendsto (fun i => 1 - Real.exp (-(∑ j ∈ range (N i), a i j))) l
      (𝓝 (1 - Real.exp (-μ))) :=
    tendsto_const_nhds.sub htime.neg.rexp
  have h := hdiff.add hcurve
  simpa only [zero_add, sub_add_cancel] using h

/-- Cauchy--Schwarz with the actual number of blocks, along any filter. -/
theorem tendsto_sum_abs_of_count_mul_sq {ι : Type*} (l : Filter ι) (N : ι → ℕ)
    (d : ι → ℕ → ℝ)
    (h : Tendsto (fun i => (N i : ℝ) * ∑ j ∈ range (N i), d i j ^ 2) l (𝓝 0)) :
    Tendsto (fun i => ∑ j ∈ range (N i), |d i j|) l (𝓝 0) := by
  have hsqrt : Tendsto (fun i => Real.sqrt ((N i : ℝ) *
      ∑ j ∈ range (N i), d i j ^ 2)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero] using h.sqrt
  apply squeeze_zero (fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _) _ hsqrt
  intro i
  apply Real.le_sqrt_of_sq_le
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (range (N i)) (fun _ => (1 : ℝ))
    (fun j => |d i j|)
  simpa only [one_mul, one_pow, Finset.sum_const_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, sq_abs] using hc

/--
Weighted Cauchy--Schwarz.  This version allows arbitrarily many positive-length
blocks: it controls `∑ d_j²/a_j`, not just `∑ d_j²`.
-/
theorem tendsto_sum_abs_of_weighted_sq {ι : Type*} (l : Filter ι) (N : ι → ℕ)
    (a d : ι → ℕ → ℝ) (μ : ℝ)
    (hpos : ∀ᶠ i in l, ∀ j < N i, 0 < a i j)
    (htime : Tendsto (fun i => ∑ j ∈ range (N i), a i j) l (𝓝 μ))
    (h : Tendsto (fun i => ∑ j ∈ range (N i), d i j ^ 2 / a i j) l (𝓝 0)) :
    Tendsto (fun i => ∑ j ∈ range (N i), |d i j|) l (𝓝 0) := by
  have hsqrt : Tendsto (fun i => Real.sqrt ((∑ j ∈ range (N i), a i j) *
      ∑ j ∈ range (N i), d i j ^ 2 / a i j)) l (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using (htime.mul h).sqrt
  apply squeeze_zero' (Filter.Eventually.of_forall fun i =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _) _ hsqrt
  filter_upwards [hpos] with i hi
  apply Real.le_sqrt_of_sq_le
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro j hj
    exact (hi j (Finset.mem_range.mp hj)).le
  · intro j hj
    exact div_nonneg (sq_nonneg _) (hi j (Finset.mem_range.mp hj)).le
  · intro j hj
    have hne : a i j ≠ 0 := (hi j (Finset.mem_range.mp hj)).ne'
    rw [sq_abs, mul_div_cancel₀ _ hne]

/-- Adding two families of errors whose absolute sums vanish preserves that property. -/
theorem tendsto_sum_abs_add {ι : Type*} (l : Filter ι) (N : ι → ℕ)
    (d e : ι → ℕ → ℝ)
    (hd : Tendsto (fun i => ∑ j ∈ range (N i), |d i j|) l (𝓝 0))
    (he : Tendsto (fun i => ∑ j ∈ range (N i), |e i j|) l (𝓝 0)) :
    Tendsto (fun i => ∑ j ∈ range (N i), |d i j + e i j|) l (𝓝 0) := by
  have h : Tendsto (fun i => (∑ j ∈ range (N i), |d i j|) +
      ∑ j ∈ range (N i), |e i j|) l (𝓝 0) := by
    simpa only [zero_add] using hd.add he
  apply squeeze_zero (fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _) _ h
  intro i
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => abs_add_le (d i j) (e i j)

/-- A block-count-sensitive squared-discrepancy version of the recurrence criterion. -/
theorem tendsto_of_recurrence_count_sq {ι : Type*} (l : Filter ι) (N : ι → ℕ)
    (a d e u : ι → ℕ → ℝ) (μ : ℝ)
    (hstep : ∀ᶠ i in l, ∀ j < N i, 0 ≤ a i j ∧ a i j ≤ 1)
    (hrec : ∀ᶠ i in l, ∀ j < N i,
      u i (j + 1) = (1 - a i j) * u i j + a i j - (d i j + e i j))
    (hstart : Tendsto (fun i => u i 0) l (𝓝 0))
    (htime : Tendsto (fun i => ∑ j ∈ range (N i), a i j) l (𝓝 μ))
    (hmesh : Tendsto (fun i => ∑ j ∈ range (N i), a i j ^ 2) l (𝓝 0))
    (hdisc : Tendsto (fun i => (N i : ℝ) * ∑ j ∈ range (N i), d i j ^ 2) l (𝓝 0))
    (hdup : Tendsto (fun i => ∑ j ∈ range (N i), |e i j|) l (𝓝 0)) :
    Tendsto (fun i => u i (N i)) l (𝓝 (1 - Real.exp (-μ))) := by
  apply tendsto_of_recurrence l N a (fun i j => d i j + e i j) u μ
    hstep hrec hstart htime hmesh
  exact tendsto_sum_abs_add l N d e (tendsto_sum_abs_of_count_mul_sq l N d hdisc) hdup

/-- A length-weighted squared-discrepancy version, allowing arbitrarily short blocks. -/
theorem tendsto_of_recurrence_weighted_sq {ι : Type*} (l : Filter ι) (N : ι → ℕ)
    (a d e u : ι → ℕ → ℝ) (μ : ℝ)
    (hstep : ∀ᶠ i in l, ∀ j < N i, 0 < a i j ∧ a i j ≤ 1)
    (hrec : ∀ᶠ i in l, ∀ j < N i,
      u i (j + 1) = (1 - a i j) * u i j + a i j - (d i j + e i j))
    (hstart : Tendsto (fun i => u i 0) l (𝓝 0))
    (htime : Tendsto (fun i => ∑ j ∈ range (N i), a i j) l (𝓝 μ))
    (hmesh : Tendsto (fun i => ∑ j ∈ range (N i), a i j ^ 2) l (𝓝 0))
    (hdisc : Tendsto (fun i => ∑ j ∈ range (N i), d i j ^ 2 / a i j) l (𝓝 0))
    (hdup : Tendsto (fun i => ∑ j ∈ range (N i), |e i j|) l (𝓝 0)) :
    Tendsto (fun i => u i (N i)) l (𝓝 (1 - Real.exp (-μ))) := by
  apply tendsto_of_recurrence l N a (fun i j => d i j + e i j) u μ
    (hstep.mono fun _ h j hj => ⟨(h j hj).1.le, (h j hj).2⟩)
    hrec hstart htime hmesh
  exact tendsto_sum_abs_add l N d e
    (tendsto_sum_abs_of_weighted_sq l N a d μ (hstep.mono fun _ h j hj => (h j hj).1)
      htime hdisc) hdup

/-! ## The exact finite combinatorics -/

variable {α β : Type*} [DecidableEq β]

/-- Indices in the current block whose values have already appeared. -/
def oldEntries (S : Finset β) (B : Finset α) (x : α → β) : Finset α :=
  B.filter fun k => x k ∈ S

/-- Indices in the current block whose values are not in the previous support. -/
def freshEntries (S : Finset β) (B : Finset α) (x : α → β) : Finset α :=
  B.filter fun k => x k ∉ S

/-- Excess occurrences among the values that are new at the start of the block. -/
def freshDuplicates (S : Finset β) (B : Finset α) (x : α → β) : ℕ :=
  (freshEntries S B x).card - ((freshEntries S B x).image x).card

/-- All repeated occurrences within a block, including repetitions of old values. -/
def withinDuplicates (B : Finset α) (x : α → β) : ℕ :=
  B.card - (B.image x).card

/-- Entry-by-entry overlap minus its nominal expectation `(length/q) * |S|`. -/
noncomputable def discrepancy (q : ℝ) (S : Finset β) (B : Finset α) (x : α → β) : ℝ :=
  ((oldEntries S B x).card : ℝ) - (B.card : ℝ) / q * (S.card : ℝ)

/-- The image of the fresh entries is exactly the part of the block image outside `S`. -/
theorem image_freshEntries (S : Finset β) (B : Finset α) (x : α → β) :
    (freshEntries S B x).image x = B.image x \ S := by
  classical
  ext y
  simp only [freshEntries, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨k, ⟨hk, hnew⟩, rfl⟩
    exact ⟨⟨k, hk, rfl⟩, hnew⟩
  · rintro ⟨⟨k, hk, rfl⟩, hnew⟩
    exact ⟨k, ⟨hk, hnew⟩, rfl⟩

/-- Exact cardinality balance for adding an arbitrary finite block to a prior support. -/
theorem support_card_balance (S : Finset β) (B : Finset α) (x : α → β) :
    (S ∪ B.image x).card + (oldEntries S B x).card + freshDuplicates S B x =
      S.card + B.card := by
  classical
  have hpart : (oldEntries S B x).card + (freshEntries S B x).card = B.card := by
    simpa only [oldEntries, freshEntries] using
      (Finset.card_filter_add_card_filter_not (s := B) (fun k => x k ∈ S))
  have hdup : ((freshEntries S B x).image x).card + freshDuplicates S B x =
      (freshEntries S B x).card := by
    dsimp only [freshDuplicates]
    exact Nat.add_sub_of_le Finset.card_image_le
  have hsupport : ((freshEntries S B x).image x).card + S.card =
      (S ∪ B.image x).card := by
    rw [image_freshEntries]
    simpa only [Finset.union_comm] using (Finset.card_sdiff_add_card (B.image x) S)
  omega

/-- The exact real-valued recurrence for one arbitrary block.  It even holds at `q = 0`. -/
theorem support_card_recurrence (q : ℝ) (S : Finset β) (B : Finset α) (x : α → β) :
    ((S ∪ B.image x).card : ℝ) =
      (1 - (B.card : ℝ) / q) * (S.card : ℝ) + (B.card : ℝ) -
        discrepancy q S B x - (freshDuplicates S B x : ℝ) := by
  have h : ((S ∪ B.image x).card : ℝ) + (oldEntries S B x).card +
      (freshDuplicates S B x : ℝ) = (S.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast support_card_balance S B x
  dsimp only [discrepancy]
  linarith

/-- The consecutive indices in the `j`th block, represented by two boundaries. -/
def blockIndices (b : ℕ → ℕ) (j : ℕ) : Finset ℕ := Finset.Ico (b j) (b (j + 1))

/-- Length of the `j`th block. -/
def blockLength (b : ℕ → ℕ) (j : ℕ) : ℕ := b (j + 1) - b j

/-- The set of values seen strictly before the `j`th block. -/
def previousSupport (x : ℕ → β) (b : ℕ → ℕ) (j : ℕ) : Finset β :=
  (Finset.range (b j)).image x

/-- The discrepancy for the `j`th consecutive block. -/
noncomputable def blockDiscrepancy (q : ℝ) (x : ℕ → β) (b : ℕ → ℕ) (j : ℕ) : ℝ :=
  discrepancy q (previousSupport x b j) (blockIndices b j) x

/-- The number of repeated fresh occurrences within the `j`th block. -/
def blockDuplicates (x : ℕ → β) (b : ℕ → ℕ) (j : ℕ) : ℕ :=
  freshDuplicates (previousSupport x b j) (blockIndices b j) x

/-- Consecutive boundaries make the next support the union with the current block image. -/
theorem previousSupport_succ (x : ℕ → β) (b : ℕ → ℕ) (j : ℕ)
    (hb : b j ≤ b (j + 1)) :
    previousSupport x b (j + 1) = previousSupport x b j ∪ (blockIndices b j).image x := by
  classical
  unfold previousSupport blockIndices
  rw [← Finset.image_union]
  congr 1
  ext k
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
  omega

/-- The stated block recurrence, with the corrected duplicate term. -/
theorem block_card_recurrence (q : ℝ) (x : ℕ → β) (b : ℕ → ℕ) (j : ℕ)
    (hb : b j ≤ b (j + 1)) :
    ((previousSupport x b (j + 1)).card : ℝ) =
      (1 - (blockLength b j : ℝ) / q) * ((previousSupport x b j).card : ℝ) +
        (blockLength b j : ℝ) - blockDiscrepancy q x b j -
          (blockDuplicates x b j : ℝ) := by
  rw [previousSupport_succ x b j hb]
  simpa only [blockDiscrepancy, blockDuplicates, blockIndices, blockLength, Nat.card_Ico] using
    support_card_recurrence q (previousSupport x b j) (blockIndices b j) x

/-- Block lengths telescope for any nondecreasing finite sequence of boundaries. -/
theorem sum_blockLength (b : ℕ → ℕ) (n : ℕ)
    (hb : ∀ j < n, b j ≤ b (j + 1)) :
    (∑ j ∈ range n, (blockLength b j : ℝ)) = (b n : ℝ) - (b 0 : ℝ) := by
  calc
    (∑ j ∈ range n, (blockLength b j : ℝ)) =
        ∑ j ∈ range n, ((b (j + 1) : ℝ) - (b j : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [blockLength, Nat.cast_sub (hb j (Finset.mem_range.mp hj))]
    _ = (b n : ℝ) - (b 0 : ℝ) := Finset.sum_range_sub (fun j => (b j : ℝ)) n

/-- Data asserting that the first `N` consecutive blocks partition `range q`. -/
structure BlockPartition (q N H : ℕ) (b : ℕ → ℕ) : Prop where
  q_pos : 0 < q
  start : b 0 = 0
  finish : b N = q
  ordered : ∀ j < N, b j ≤ b (j + 1)
  length_le : ∀ j < N, blockLength b j ≤ H

/-- The fraction of the word represented by a block. -/
noncomputable def normalizedStep (q : ℝ) (b : ℕ → ℕ) (j : ℕ) : ℝ :=
  (blockLength b j : ℝ) / q

/-- The occupied fraction at a block boundary. -/
noncomputable def normalizedSupport (q : ℝ) (x : ℕ → β) (b : ℕ → ℕ) (j : ℕ) : ℝ :=
  ((previousSupport x b j).card : ℝ) / q

/-- The discrepancy scaled by `q`. -/
noncomputable def normalizedDiscrepancy (q : ℝ) (x : ℕ → β) (b : ℕ → ℕ) (j : ℕ) : ℝ :=
  blockDiscrepancy q x b j / q

/-- The fresh-duplicate count scaled by `q`. -/
noncomputable def normalizedDuplicates (q : ℝ) (x : ℕ → β) (b : ℕ → ℕ) (j : ℕ) : ℝ :=
  (blockDuplicates x b j : ℝ) / q

/-- Dividing the exact recurrence by `q` gives the normalized recurrence. -/
theorem normalized_block_recurrence (q : ℝ) (x : ℕ → β) (b : ℕ → ℕ) (j : ℕ)
    (hb : b j ≤ b (j + 1)) :
    normalizedSupport q x b (j + 1) =
      (1 - normalizedStep q b j) * normalizedSupport q x b j + normalizedStep q b j -
        (normalizedDiscrepancy q x b j + normalizedDuplicates q x b j) := by
  unfold normalizedSupport normalizedStep normalizedDiscrepancy normalizedDuplicates
  rw [block_card_recurrence q x b j hb]
  ring

/-- Normalized block lengths sum to one in a genuine partition. -/
theorem sum_normalizedStep (q N H : ℕ) (b : ℕ → ℕ) (hp : BlockPartition q N H b) :
    (∑ j ∈ range N, normalizedStep (q : ℝ) b j) = 1 := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp.q_pos)
  simp only [normalizedStep, ← Finset.sum_div, sum_blockLength b N hp.ordered,
    hp.start, hp.finish, Nat.cast_zero, sub_zero, div_self hq]

/-- Every normalized step of a valid partition lies in `[0,1]`. -/
theorem normalizedStep_mem_unit (q N H : ℕ) (b : ℕ → ℕ) (hp : BlockPartition q N H b)
    (j : ℕ) (hj : j < N) : 0 ≤ normalizedStep (q : ℝ) b j ∧
      normalizedStep (q : ℝ) b j ≤ 1 := by
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hnonneg (k : ℕ) : 0 ≤ normalizedStep (q : ℝ) b k :=
    div_nonneg (Nat.cast_nonneg _) hq
  constructor
  · exact hnonneg j
  · calc
      normalizedStep (q : ℝ) b j ≤ ∑ k ∈ range N, normalizedStep (q : ℝ) b k :=
        Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_range.mpr hj)
      _ = 1 := sum_normalizedStep q N H b hp

/-- The sum of squared normalized lengths is at most `H/q`. -/
theorem normalizedStep_sq_sum_le (q N H : ℕ) (b : ℕ → ℕ)
    (hp : BlockPartition q N H b) :
    (∑ j ∈ range N, normalizedStep (q : ℝ) b j ^ 2) ≤ (H : ℝ) / q := by
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  calc
    (∑ j ∈ range N, normalizedStep (q : ℝ) b j ^ 2) ≤
        ∑ j ∈ range N, ((H : ℝ) / q) * normalizedStep (q : ℝ) b j := by
      apply Finset.sum_le_sum
      intro j hj
      have h0 := (normalizedStep_mem_unit q N H b hp j (Finset.mem_range.mp hj)).1
      have h1 : normalizedStep (q : ℝ) b j ≤ (H : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ hq
        exact_mod_cast hp.length_le j (Finset.mem_range.mp hj)
      nlinarith
    _ = (H : ℝ) / q := by rw [← Finset.mul_sum, sum_normalizedStep q N H b hp, mul_one]

/-- The initial normalized support is empty. -/
theorem normalizedSupport_zero (q N H : ℕ) (x : ℕ → β) (b : ℕ → ℕ)
    (hp : BlockPartition q N H b) : normalizedSupport (q : ℝ) x b 0 = 0 := by
  simp [normalizedSupport, previousSupport, hp.start]

/-- At the last boundary the support is the image of the entire word. -/
theorem normalizedSupport_last (q N H : ℕ) (x : ℕ → β) (b : ℕ → ℕ)
    (hp : BlockPartition q N H b) :
    normalizedSupport (q : ℝ) x b N = (((range q).image x).card : ℝ) / q := by
  simp [normalizedSupport, previousSupport, hp.finish]

/--
A completely finite quantitative block estimate.  It applies to every word,
every (possibly adaptively chosen) partition, and allows empty blocks.
-/
theorem image_error_le (q N H : ℕ) (x : ℕ → β) (b : ℕ → ℕ)
    (hp : BlockPartition q N H b) :
    |(((range q).image x).card : ℝ) / q - (1 - Real.exp (-1))| ≤
      (H : ℝ) / q + (∑ j ∈ range N, |normalizedDiscrepancy (q : ℝ) x b j|) +
        ∑ j ∈ range N, normalizedDuplicates (q : ℝ) x b j := by
  let a := normalizedStep (q : ℝ) b
  let d := normalizedDiscrepancy (q : ℝ) x b
  let e := normalizedDuplicates (q : ℝ) x b
  let u := normalizedSupport (q : ℝ) x b
  have hstep : ∀ j < N, 0 ≤ a j ∧ a j ≤ 1 :=
    normalizedStep_mem_unit q N H b hp
  have hrec : ∀ j < N, u (j + 1) = (1 - a j) * u j + a j - (d j + e j) :=
    fun j hj => normalized_block_recurrence _ x b j (hp.ordered j hj)
  have hest := recurrence_exp_error a (fun j => d j + e j) u N hstep hrec
  have hsum : (∑ j ∈ range N, a j) = 1 := sum_normalizedStep q N H b hp
  have hstart : u 0 = 0 := normalizedSupport_zero q N H x b hp
  have hlast : u N = (((range q).image x).card : ℝ) / q :=
    normalizedSupport_last q N H x b hp
  rw [hsum, hstart, hlast] at hest
  simp only [abs_zero, zero_add] at hest
  apply hest.trans
  have he0 (j : ℕ) : 0 ≤ e j := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    (∑ j ∈ range N, (a j ^ 2 + |d j + e j|)) ≤
        ∑ j ∈ range N, (a j ^ 2 + (|d j| + e j)) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := abs_add_le (d j) (e j)
      rw [abs_of_nonneg (he0 j)] at h
      linarith
    _ = (∑ j ∈ range N, a j ^ 2) + (∑ j ∈ range N, |d j|) +
        ∑ j ∈ range N, e j := by simp only [Finset.sum_add_distrib, add_assoc]
    _ ≤ (H : ℝ) / q + (∑ j ∈ range N, |d j|) + ∑ j ∈ range N, e j := by
      gcongr
      exact normalizedStep_sq_sum_le q N H b hp

/--
Finite words along an arbitrary filter: small total absolute discrepancy,
small duplicate error and a vanishing mesh force the occupancy limit.
-/
theorem tendsto_image_of_blocks_abs {ι : Type*} (l : Filter ι)
    (q N H : ι → ℕ) (x : ι → ℕ → β) (b : ι → ℕ → ℕ)
    (hp : ∀ᶠ i in l, BlockPartition (q i) (N i) (H i) (b i))
    (hmesh : Tendsto (fun i => (H i : ℝ) / q i) l (𝓝 0))
    (hdisc : Tendsto (fun i => ∑ j ∈ range (N i),
      |normalizedDiscrepancy (q i : ℝ) (x i) (b i) j|) l (𝓝 0))
    (hdup : Tendsto (fun i => ∑ j ∈ range (N i),
      normalizedDuplicates (q i : ℝ) (x i) (b i) j) l (𝓝 0)) :
    Tendsto (fun i => (((range (q i)).image (x i)).card : ℝ) / q i) l
      (𝓝 (1 - Real.exp (-1))) := by
  apply (tendsto_iff_norm_sub_tendsto_zero).2
  have hbound : Tendsto (fun i => (H i : ℝ) / q i +
      (∑ j ∈ range (N i), |normalizedDiscrepancy (q i : ℝ) (x i) (b i) j|) +
      ∑ j ∈ range (N i), normalizedDuplicates (q i : ℝ) (x i) (b i) j) l (𝓝 0) := by
    simpa only [zero_add] using (hmesh.add hdisc).add hdup
  apply squeeze_zero_norm' _ hbound
  filter_upwards [hp] with i hi
  simpa only [Real.norm_eq_abs, abs_abs] using image_error_le (q i) (N i) (H i) (x i) (b i) hi

/--
An arbitrary-partition criterion in terms of the actual block count.  In
particular, `∑D² = o(qH)` is enough if `N*H = O(q)`; without that additional
condition it is not enough.
-/
theorem tendsto_image_of_blocks_count_sq {ι : Type*} (l : Filter ι)
    (q N H : ι → ℕ) (x : ι → ℕ → β) (b : ι → ℕ → ℕ)
    (hp : ∀ᶠ i in l, BlockPartition (q i) (N i) (H i) (b i))
    (hmesh : Tendsto (fun i => (H i : ℝ) / q i) l (𝓝 0))
    (hdisc : Tendsto (fun i => (N i : ℝ) *
      (∑ j ∈ range (N i), blockDiscrepancy (q i : ℝ) (x i) (b i) j ^ 2) /
        (q i : ℝ) ^ 2) l (𝓝 0))
    (hdup : Tendsto (fun i =>
      (∑ j ∈ range (N i), (blockDuplicates (x i) (b i) j : ℝ)) / q i) l (𝓝 0)) :
    Tendsto (fun i => (((range (q i)).image (x i)).card : ℝ) / q i) l
      (𝓝 (1 - Real.exp (-1))) := by
  apply tendsto_image_of_blocks_abs l q N H x b hp hmesh
  · apply tendsto_sum_abs_of_count_mul_sq l N
      (fun i j => normalizedDiscrepancy (q i : ℝ) (x i) (b i) j)
    convert hdisc using 1
    funext i
    simp only [normalizedDiscrepancy, div_pow, ← Finset.sum_div, mul_div_assoc]
  · simpa only [normalizedDuplicates, ← Finset.sum_div] using hdup

/--
A length-weighted version needs no bound on the number of positive blocks.
The square-error hypothesis is `∑ (D_j²/h_j) = o(q)`.
-/
theorem tendsto_image_of_blocks_weighted_sq {ι : Type*} (l : Filter ι)
    (q N H : ι → ℕ) (x : ι → ℕ → β) (b : ι → ℕ → ℕ)
    (hp : ∀ᶠ i in l, BlockPartition (q i) (N i) (H i) (b i))
    (hpositive : ∀ᶠ i in l, ∀ j < N i, b i j < b i (j + 1))
    (hmesh : Tendsto (fun i => (H i : ℝ) / q i) l (𝓝 0))
    (hdisc : Tendsto (fun i =>
      (∑ j ∈ range (N i), blockDiscrepancy (q i : ℝ) (x i) (b i) j ^ 2 /
        (blockLength (b i) j : ℝ)) / q i) l (𝓝 0))
    (hdup : Tendsto (fun i =>
      (∑ j ∈ range (N i), (blockDuplicates (x i) (b i) j : ℝ)) / q i) l (𝓝 0)) :
    Tendsto (fun i => (((range (q i)).image (x i)).card : ℝ) / q i) l
      (𝓝 (1 - Real.exp (-1))) := by
  apply tendsto_image_of_blocks_abs l q N H x b hp hmesh
  · apply tendsto_sum_abs_of_weighted_sq l N
      (fun i j => normalizedStep (q i : ℝ) (b i) j)
      (fun i j => normalizedDiscrepancy (q i : ℝ) (x i) (b i) j) 1
    · filter_upwards [hp, hpositive] with i hi hpos j hj
      apply div_pos _ (by exact_mod_cast hi.q_pos)
      exact_mod_cast (Nat.sub_pos_of_lt (hpos j hj))
    · apply tendsto_const_nhds.congr'
      filter_upwards [hp] with i hi
      exact (sum_normalizedStep (q i) (N i) (H i) (b i) hi).symm
    · apply hdisc.congr'
      filter_upwards [hp, hpositive] with i hi hpos
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hq : (q i : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hi.q_pos
      have hlen : (blockLength (b i) j : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt (hpos j (Finset.mem_range.mp hj)))
      simp only [normalizedDiscrepancy, normalizedStep]
      field_simp
  · simpa only [normalizedDuplicates, ← Finset.sum_div] using hdup

/-- Converting an `o(qH)` square-error estimate using `N*H/q = O(1)`. -/
theorem tendsto_count_sq_of_bounded_blocks {ι : Type*} (l : Filter ι)
    (q N H : ι → ℕ) (D : ι → ℕ → ℝ) (C : ℝ)
    (hpos : ∀ᶠ i in l, 0 < q i ∧ 0 < H i)
    (hcount : ∀ᶠ i in l, (N i : ℝ) * (H i : ℝ) / q i ≤ C)
    (hdisc : Tendsto (fun i =>
      (∑ j ∈ range (N i), D i j ^ 2) / ((q i : ℝ) * H i)) l (𝓝 0)) :
    Tendsto (fun i => (N i : ℝ) * (∑ j ∈ range (N i), D i j ^ 2) /
      (q i : ℝ) ^ 2) l (𝓝 0) := by
  have hbound : Tendsto (fun i => C *
      ((∑ j ∈ range (N i), D i j ^ 2) / ((q i : ℝ) * H i))) l (𝓝 0) := by
    simpa only [mul_zero] using hdisc.const_mul C
  apply squeeze_zero' _ _ hbound
  · filter_upwards with i
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
  · filter_upwards [hpos, hcount] with i hi hc
    have hq : (q i : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hi.1
    have hH : (H i : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hi.2
    have hE : 0 ≤ (∑ j ∈ range (N i), D i j ^ 2) / ((q i : ℝ) * H i) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have heq : (N i : ℝ) * (∑ j ∈ range (N i), D i j ^ 2) / (q i : ℝ) ^ 2 =
        ((N i : ℝ) * H i / q i) *
          ((∑ j ∈ range (N i), D i j ^ 2) / ((q i : ℝ) * H i)) := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right hc hE

/--
The unweighted criterion with the necessary block-count bound made explicit:
`H/q → 0`, `N*H/q` bounded, `∑D²/(qH) → 0`, and `∑δ/q → 0`.
No lower bound on individual block lengths is assumed.
-/
theorem tendsto_image_of_blocks_balanced_sq {ι : Type*} (l : Filter ι)
    (q N H : ι → ℕ) (x : ι → ℕ → β) (b : ι → ℕ → ℕ) (C : ℝ)
    (hp : ∀ᶠ i in l, BlockPartition (q i) (N i) (H i) (b i))
    (hHpos : ∀ᶠ i in l, 0 < H i)
    (hcount : ∀ᶠ i in l, (N i : ℝ) * (H i : ℝ) / q i ≤ C)
    (hmesh : Tendsto (fun i => (H i : ℝ) / q i) l (𝓝 0))
    (hdisc : Tendsto (fun i =>
      (∑ j ∈ range (N i), blockDiscrepancy (q i : ℝ) (x i) (b i) j ^ 2) /
        ((q i : ℝ) * H i)) l (𝓝 0))
    (hdup : Tendsto (fun i =>
      (∑ j ∈ range (N i), (blockDuplicates (x i) (b i) j : ℝ)) / q i) l (𝓝 0)) :
    Tendsto (fun i => (((range (q i)).image (x i)).card : ℝ) / q i) l
      (𝓝 (1 - Real.exp (-1))) := by
  apply tendsto_image_of_blocks_count_sq l q N H x b hp hmesh _ hdup
  apply tendsto_count_sq_of_bounded_blocks l q N H _ C _ hcount hdisc
  filter_upwards [hp, hHpos] with i hi hh
  exact ⟨hi.q_pos, hh⟩

/-! ## Bounding duplicate errors by collision pairs -/

/-- Indices which have an earlier equal-value index in the same finite set. -/
noncomputable def repeatedIndices (s : Finset ℕ) (x : ℕ → β) : Finset ℕ := by
  classical
  exact s.filter fun k => ∃ a ∈ s, a < k ∧ x a = x k

/-- The complementary set of first occurrences. -/
noncomputable def firstIndices (s : Finset ℕ) (x : ℕ → β) : Finset ℕ := by
  classical
  exact s.filter fun k => ¬ ∃ a ∈ s, a < k ∧ x a = x k

/-- Ordered equal-value pairs within a finite set of indices. -/
def collisionPairs (s : Finset ℕ) (x : ℕ → β) : Finset (ℕ × ℕ) :=
  (s.product s).filter fun ab => ab.1 < ab.2 ∧ x ab.1 = x ab.2

/-- First occurrences map bijectively to the image. -/
theorem firstIndices_card (s : Finset ℕ) (x : ℕ → β) :
    (firstIndices s x).card = (s.image x).card := by
  classical
  have hinj : Set.InjOn x (↑(firstIndices s x) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hb'.2 ⟨a, ha'.1, hlt, hab⟩
    · exact ha'.2 ⟨b, hb'.1, hgt, hab.symm⟩
  have himage : (firstIndices s x).image x = s.image x := by
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_image (Finset.filter_subset _ _)
    · intro y hy
      obtain ⟨k, hk, hky⟩ := Finset.mem_image.mp hy
      have hex : ∃ k : ℕ, k ∈ s ∧ x k = y := ⟨k, hk, hky⟩
      let a := Nat.find hex
      have ha : a ∈ s ∧ x a = y := Nat.find_spec hex
      refine Finset.mem_image.mpr ⟨a, ?_, ha.2⟩
      apply Finset.mem_filter.mpr
      refine ⟨ha.1, ?_⟩
      rintro ⟨c, hc, hca, hxc⟩
      exact (Nat.find_min hex hca) ⟨hc, hxc.trans ha.2⟩
  calc
    (firstIndices s x).card = ((firstIndices s x).image x).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ = (s.image x).card := congrArg Finset.card himage

/-- Image deficit is exactly the number of repeated indices. -/
theorem repeatedIndices_card (s : Finset ℕ) (x : ℕ → β) :
    (repeatedIndices s x).card = s.card - (s.image x).card := by
  classical
  have hpart : (repeatedIndices s x).card + (firstIndices s x).card = s.card := by
    simpa only [repeatedIndices, firstIndices] using
      (Finset.card_filter_add_card_filter_not (s := s)
        (fun k => ∃ a ∈ s, a < k ∧ x a = x k))
  rw [firstIndices_card] at hpart
  omega

/-- Projecting collision pairs onto their second coordinate gives the repeated indices. -/
theorem repeatedIndices_eq_image_collisionPairs (s : Finset ℕ) (x : ℕ → β) :
    repeatedIndices s x = (collisionPairs s x).image Prod.snd := by
  classical
  ext k
  constructor
  · intro hk
    obtain ⟨hk, a, ha, halt, heq⟩ := Finset.mem_filter.mp hk
    apply Finset.mem_image.mpr
    refine ⟨(a, k), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hk⟩, halt, heq⟩
  · intro hk
    obtain ⟨⟨a, v⟩, hab, hvk⟩ := Finset.mem_image.mp hk
    have hf := Finset.mem_filter.mp hab
    have hprod := Finset.mem_product.mp hf.1
    change v = k at hvk
    subst v
    exact Finset.mem_filter.mpr ⟨hprod.2, a, hprod.1, hf.2.1, hf.2.2⟩

/-- Fresh duplicates form part of the total within-block duplicate count. -/
theorem freshDuplicates_le_withinDuplicates (S : Finset β) (B : Finset ℕ) (x : ℕ → β) :
    freshDuplicates S B x ≤ withinDuplicates B x := by
  classical
  let fresh := freshEntries S B x
  have hsub : fresh ⊆ B := Finset.filter_subset _ _
  calc
    freshDuplicates S B x = (repeatedIndices fresh x).card :=
      (repeatedIndices_card fresh x).symm
    _ ≤ (repeatedIndices B x).card := by
      apply Finset.card_le_card
      intro k hk
      obtain ⟨hk, a, ha, halt, heq⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hsub hk, a, hsub ha, halt, heq⟩
    _ = withinDuplicates B x := repeatedIndices_card B x

/-- Total within-block duplicate occurrences are at most the collision-pair count. -/
theorem withinDuplicates_le_collisionPairs (B : Finset ℕ) (x : ℕ → β) :
    withinDuplicates B x ≤ (collisionPairs B x).card := by
  calc
    withinDuplicates B x = (repeatedIndices B x).card := (repeatedIndices_card B x).symm
    _ = ((collisionPairs B x).image Prod.snd).card := by
      rw [repeatedIndices_eq_image_collisionPairs]
    _ ≤ (collisionPairs B x).card := Finset.card_image_le

/-- The number of fresh duplicates in a block is at most its collision-pair count. -/
theorem freshDuplicates_le_collisionPairs (S : Finset β) (B : Finset ℕ) (x : ℕ → β) :
    freshDuplicates S B x ≤ (collisionPairs B x).card :=
  (freshDuplicates_le_withinDuplicates S B x).trans (withinDuplicates_le_collisionPairs B x)

/-- All equal-value pairs in the word with positive gap strictly smaller than `H`. -/
def shortCollisionPairs (q H : ℕ) (x : ℕ → β) : Finset (ℕ × ℕ) :=
  ((range q).product (range q)).filter fun ab =>
    ab.1 < ab.2 ∧ ab.2 - ab.1 < H ∧ x ab.1 = x ab.2

/-- Monotonicity of boundaries within a finite partition. -/
theorem boundary_le (N : ℕ) (b : ℕ → ℕ) (hordered : ∀ j < N, b j ≤ b (j + 1))
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) : b j ≤ b k := by
  have h : ∀ k, j ≤ k → k ≤ N → b j ≤ b k := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k hjk ih =>
      intro hk
      exact (ih (by omega)).trans (hordered k (by omega))
  exact h k hjk hk

/-- Within-block collision-pair sets are disjoint and lie in the short-gap pair set. -/
theorem sum_blockCollisionPairs_le_shortCollisionPairs (q N H : ℕ) (x : ℕ → β)
    (b : ℕ → ℕ) (hp : BlockPartition q N H b) :
    (∑ j ∈ range N, (collisionPairs (blockIndices b j) x).card) ≤
      (shortCollisionPairs q H x).card := by
  classical
  let P : ℕ → Finset (ℕ × ℕ) := fun j => collisionPairs (blockIndices b j) x
  have hdisj : (↑(range N) : Set ℕ).PairwiseDisjoint P := by
    intro j hj k hk hjk
    apply Finset.disjoint_left.mpr
    intro ab hjab hkab
    have hjf := Finset.mem_filter.mp hjab
    have hkf := Finset.mem_filter.mp hkab
    have hjp := Finset.mem_product.mp hjf.1
    have hkp := Finset.mem_product.mp hkf.1
    have hjfirst := Finset.mem_Ico.mp hjp.1
    have hkfirst := Finset.mem_Ico.mp hkp.1
    rcases lt_or_gt_of_ne hjk with hjk' | hkj'
    · have hsep := boundary_le N b hp.ordered (show j + 1 ≤ k by omega)
        (by have := Finset.mem_range.mp hk; omega)
      omega
    · have hsep := boundary_le N b hp.ordered (show k + 1 ≤ j by omega)
        (by have := Finset.mem_range.mp hj; omega)
      omega
  have hsub : (range N).biUnion P ⊆ shortCollisionPairs q H x := by
    intro ab hab
    obtain ⟨j, hj, hjab⟩ := Finset.mem_biUnion.mp hab
    have hjlt : j < N := Finset.mem_range.mp hj
    have hf := Finset.mem_filter.mp hjab
    have hprod := Finset.mem_product.mp hf.1
    have hfirst := Finset.mem_Ico.mp hprod.1
    have hsecond := Finset.mem_Ico.mp hprod.2
    have hend : b (j + 1) ≤ q := by
      rw [← hp.finish]
      exact boundary_le N b hp.ordered (by omega) (le_refl N)
    have hlength := hp.length_le j hjlt
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    · refine ⟨hf.2.1, ?_, hf.2.2⟩
      dsimp [blockLength] at hlength
      omega
  calc
    (∑ j ∈ range N, (P j).card) = ((range N).biUnion P).card :=
      (Finset.card_biUnion hdisj).symm
    _ ≤ (shortCollisionPairs q H x).card := Finset.card_le_card hsub

/--
Across any adaptive partition, even all within-block duplicates (not just
fresh duplicates) are bounded by the total number of short-gap pairs.
-/
theorem sum_withinDuplicates_le_shortCollisionPairs (q N H : ℕ) (x : ℕ → β)
    (b : ℕ → ℕ) (hp : BlockPartition q N H b) :
    (∑ j ∈ range N, withinDuplicates (blockIndices b j) x) ≤
      (shortCollisionPairs q H x).card := by
  calc
    (∑ j ∈ range N, withinDuplicates (blockIndices b j) x) ≤
        ∑ j ∈ range N, (collisionPairs (blockIndices b j) x).card := by
      exact Finset.sum_le_sum fun j _ => withinDuplicates_le_collisionPairs _ _
    _ ≤ (shortCollisionPairs q H x).card :=
      sum_blockCollisionPairs_le_shortCollisionPairs q N H x b hp

/-- The same short-gap bound for the fresh duplicate errors in the recurrence. -/
theorem sum_blockDuplicates_le_shortCollisionPairs (q N H : ℕ) (x : ℕ → β)
    (b : ℕ → ℕ) (hp : BlockPartition q N H b) :
    (∑ j ∈ range N, blockDuplicates x b j) ≤ (shortCollisionPairs q H x).card := by
  calc
    (∑ j ∈ range N, blockDuplicates x b j) ≤
        ∑ j ∈ range N, withinDuplicates (blockIndices b j) x := by
      exact Finset.sum_le_sum fun j _ =>
        freshDuplicates_le_withinDuplicates (previousSupport x b j) (blockIndices b j) x
    _ ≤ (shortCollisionPairs q H x).card :=
      sum_withinDuplicates_le_shortCollisionPairs q N H x b hp

/-! ## Factorial specialization -/

/-- The factorial word with index set `range p`; adding index zero changes no image for `p > 1`. -/
def factorialWord (p k : ℕ) : ℕ := k.factorial % p

/-- Short gaps in the factorial word are among the pairs bounded in `CollisionBounds`. -/
theorem factorial_shortCollisionPairs_subset (p H : ℕ) :
    shortCollisionPairs p H (factorialWord p) ⊆
      Erdos478.factorialShortGapCollisions p (H - 1) := by
  intro ab hab
  have hf := Finset.mem_filter.mp hab
  have hprod := Finset.mem_product.mp hf.1
  have ha := Finset.mem_range.mp hprod.1
  have hb := Finset.mem_range.mp hprod.2
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, ha⟩, Finset.mem_Ico.mpr ⟨Nat.zero_le _, hb⟩⟩
  · exact ⟨hf.2.1, by omega, hf.2.2.2⟩

/-- Even total within-block duplicates satisfy the factorial triangular bound. -/
theorem factorial_sum_withinDuplicates_le (p N H : ℕ) (b : ℕ → ℕ) (hp : p.Prime)
    (hpart : BlockPartition p N H b) :
    (∑ j ∈ range N, withinDuplicates (blockIndices b j) (factorialWord p)) ≤
      H * (H - 1) / 2 := by
  have harith : (H - 1) * ((H - 1) + 1) / 2 = H * (H - 1) / 2 := by
    cases H with
    | zero => simp
    | succ H => simp [Nat.mul_comm]
  calc
    (∑ j ∈ range N, withinDuplicates (blockIndices b j) (factorialWord p)) ≤
        (shortCollisionPairs p H (factorialWord p)).card :=
      sum_withinDuplicates_le_shortCollisionPairs p N H (factorialWord p) b hpart
    _ ≤ (Erdos478.factorialShortGapCollisions p (H - 1)).card :=
      Finset.card_le_card (factorial_shortCollisionPairs_subset p H)
    _ ≤ (H - 1) * ((H - 1) + 1) / 2 :=
      Erdos478.factorialShortGapCollisions_card_le p (H - 1) hp
    _ = H * (H - 1) / 2 := harith

/-- The same bound for the fresh duplicate errors in the recurrence. -/
theorem factorial_sum_blockDuplicates_le (p N H : ℕ) (b : ℕ → ℕ) (hp : p.Prime)
    (hpart : BlockPartition p N H b) :
    (∑ j ∈ range N, blockDuplicates (factorialWord p) b j) ≤ H * (H - 1) / 2 := by
  calc
    (∑ j ∈ range N, blockDuplicates (factorialWord p) b j) ≤
        ∑ j ∈ range N, withinDuplicates (blockIndices b j) (factorialWord p) := by
      exact Finset.sum_le_sum fun j _ =>
        freshDuplicates_le_withinDuplicates (previousSupport (factorialWord p) b j)
          (blockIndices b j) (factorialWord p)
    _ ≤ H * (H - 1) / 2 := factorial_sum_withinDuplicates_le p N H b hp hpart

/-- Including `0!` in the factorial word does not change the image when `1 < p`. -/
theorem factorialWord_image_eq_spec (p : ℕ) (hp : 1 < p) :
    (range p).image (factorialWord p) =
      (Finset.Ico 1 p).image (fun k => k.factorial % p) := by
  apply Finset.Subset.antisymm
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    have hk' := Finset.mem_range.mp hk
    by_cases hz : k = 0
    · subst k
      refine Finset.mem_image.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_refl _, hp⟩, ?_⟩
      simp [factorialWord]
    · refine Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨by omega, hk'⟩, rfl⟩
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2, rfl⟩

/-- A partition of a positive-length word must have a positive length bound. -/
theorem BlockPartition.H_pos {q N H : ℕ} {b : ℕ → ℕ} (hp : BlockPartition q N H b) :
    0 < H := by
  by_contra hH
  have hz : H = 0 := by omega
  have hzero : (∑ j ∈ range N, (blockLength b j : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h := hp.length_le j (Finset.mem_range.mp hj)
    have hlen : blockLength b j = 0 := by omega
    simp [hlen]
  have hsum := sum_blockLength b N hp.ordered
  rw [hzero, hp.start, hp.finish] at hsum
  have hq : 0 < (q : ℝ) := by exact_mod_cast hp.q_pos
  simp only [Nat.cast_zero, sub_zero] at hsum
  linarith

/-- The hypothesis `H = o(√q)` implies the convenient form `H²/q → 0`. -/
theorem tendsto_sq_div_of_div_sqrt {ι : Type*} (l : Filter ι) (q H : ι → ℕ)
    (h : Tendsto (fun i => (H i : ℝ) / Real.sqrt (q i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i => (H i : ℝ) ^ 2 / q i) l (𝓝 0) := by
  have hs : Tendsto (fun i => ((H i : ℝ) / Real.sqrt (q i : ℝ)) ^ 2) l (𝓝 0) := by
    simpa using h.pow 2
  apply hs.congr
  intro i
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- For natural block lengths, `H²/q → 0` implies `H/q → 0`. -/
theorem tendsto_mesh_of_sq_div {ι : Type*} (l : Filter ι) (q H : ι → ℕ)
    (hH : ∀ᶠ i in l, 0 < H i)
    (hscale : Tendsto (fun i => (H i : ℝ) ^ 2 / q i) l (𝓝 0)) :
    Tendsto (fun i => (H i : ℝ) / q i) l (𝓝 0) := by
  apply squeeze_zero' _ _ hscale
  · filter_upwards with i
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [hH] with i hi
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h1 : (1 : ℝ) ≤ H i := by exact_mod_cast hi
    have h0 : 0 ≤ (H i : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (show 0 ≤ (H i : ℝ) - 1 by linarith)]

/-- Factorial duplicate errors automatically vanish under the `H²/p → 0` scale. -/
theorem tendsto_factorial_duplicates {ι : Type*} (l : Filter ι)
    (p N H : ι → ℕ) (b : ι → ℕ → ℕ)
    (hprime : ∀ᶠ i in l, (p i).Prime)
    (hp : ∀ᶠ i in l, BlockPartition (p i) (N i) (H i) (b i))
    (hscale : Tendsto (fun i => (H i : ℝ) ^ 2 / p i) l (𝓝 0)) :
    Tendsto (fun i =>
      (∑ j ∈ range (N i), (blockDuplicates (factorialWord (p i)) (b i) j : ℝ)) /
        p i) l (𝓝 0) := by
  apply squeeze_zero' _ _ hscale
  · filter_upwards with i
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [hp, hprime] with i hi hprime_i
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hbound := factorial_sum_blockDuplicates_le (p i) (N i) (H i) (b i) hprime_i hi
    have hnat : (∑ j ∈ range (N i), blockDuplicates (factorialWord (p i)) (b i) j) ≤
        H i * H i := by
      calc
        _ ≤ H i * (H i - 1) / 2 := hbound
        _ ≤ H i * (H i - 1) := Nat.div_le_self _ _
        _ ≤ H i * H i := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hreal : ((∑ j ∈ range (N i), blockDuplicates (factorialWord (p i)) (b i) j) : ℝ) ≤
        ((H i * H i : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_sum, Nat.cast_mul, pow_two] using hreal

/--
Conditional factorial reduction along an arbitrary filter of prime moduli.
The short-gap result supplies the duplicate bound automatically.  The only
number-theoretic distribution hypothesis left is the displayed block
square-discrepancy limit; `N*H/p` must also be bounded.
-/
theorem factorial_image_of_adaptive_blocks {ι : Type*} (l : Filter ι)
    (p N H : ι → ℕ) (b : ι → ℕ → ℕ) (C : ℝ)
    (hprime : ∀ᶠ i in l, (p i).Prime)
    (hp : ∀ᶠ i in l, BlockPartition (p i) (N i) (H i) (b i))
    (hcount : ∀ᶠ i in l, (N i : ℝ) * (H i : ℝ) / p i ≤ C)
    (hscale : Tendsto (fun i => (H i : ℝ) ^ 2 / p i) l (𝓝 0))
    (hdisc : Tendsto (fun i =>
      (∑ j ∈ range (N i), blockDiscrepancy (p i : ℝ) (factorialWord (p i)) (b i) j ^ 2) /
        ((p i : ℝ) * H i)) l (𝓝 0)) :
    Tendsto (fun i => (((Finset.Ico 1 (p i)).image
      (fun k => k.factorial % p i)).card : ℝ) / p i) l
        (𝓝 (1 - 1 / Real.exp 1)) := by
  have hH : ∀ᶠ i in l, 0 < H i := hp.mono fun _ hi => hi.H_pos
  have hmesh := tendsto_mesh_of_sq_div l p H hH hscale
  have hdup := tendsto_factorial_duplicates l p N H b hprime hp hscale
  have h := tendsto_image_of_blocks_balanced_sq l p N H (fun i => factorialWord (p i)) b C hp hH hcount
    hmesh hdisc hdup
  have himage : (fun i => (((range (p i)).image (factorialWord (p i))).card : ℝ) / p i) =ᶠ[l]
      (fun i => (((Finset.Ico 1 (p i)).image (fun k => k.factorial % p i)).card : ℝ) / p i) := by
    filter_upwards [hprime] with i hi
    rw [factorialWord_image_eq_spec (p i) hi.one_lt]
  have h' := h.congr' himage
  simpa only [Real.exp_neg, one_div] using h'

/--
A factorial reduction with arbitrary positive block lengths and weighted
square-discrepancy; this version imposes no block-count condition.
-/
theorem factorial_image_of_adaptive_blocks_weighted {ι : Type*} (l : Filter ι)
    (p N H : ι → ℕ) (b : ι → ℕ → ℕ)
    (hprime : ∀ᶠ i in l, (p i).Prime)
    (hp : ∀ᶠ i in l, BlockPartition (p i) (N i) (H i) (b i))
    (hpositive : ∀ᶠ i in l, ∀ j < N i, b i j < b i (j + 1))
    (hscale : Tendsto (fun i => (H i : ℝ) ^ 2 / p i) l (𝓝 0))
    (hdisc : Tendsto (fun i =>
      (∑ j ∈ range (N i), blockDiscrepancy (p i : ℝ) (factorialWord (p i)) (b i) j ^ 2 /
        (blockLength (b i) j : ℝ)) / p i) l (𝓝 0)) :
    Tendsto (fun i => (((Finset.Ico 1 (p i)).image
      (fun k => k.factorial % p i)).card : ℝ) / p i) l
        (𝓝 (1 - 1 / Real.exp 1)) := by
  have hH : ∀ᶠ i in l, 0 < H i := hp.mono fun _ hi => hi.H_pos
  have hmesh := tendsto_mesh_of_sq_div l p H hH hscale
  have hdup := tendsto_factorial_duplicates l p N H b hprime hp hscale
  have h := tendsto_image_of_blocks_weighted_sq l p N H (fun i => factorialWord (p i)) b
    hp hpositive hmesh hdisc hdup
  have himage : (fun i => (((range (p i)).image (factorialWord (p i))).card : ℝ) / p i) =ᶠ[l]
      (fun i => (((Finset.Ico 1 (p i)).image (fun k => k.factorial % p i)).card : ℝ) / p i) := by
    filter_upwards [hprime] with i hi
    rw [factorialWord_image_eq_spec (p i) hi.one_lt]
  have h' := h.congr' himage
  simpa only [Real.exp_neg, one_div] using h'

/-- The filter of primes tending to infinity, as used in Erdős 478. -/
def primeFilter : Filter ℕ := atTop ⊓ principal {p : ℕ | p.Prime}

/-- The prime filter is nontrivial, since there are infinitely many primes. -/
theorem primeFilter_neBot : primeFilter.NeBot :=
  frequently_iff_neBot.mp (Nat.frequently_atTop_iff_infinite.mpr Nat.infinite_setOfPred_prime)

/-- The prime condition holds eventually along the prime filter. -/
theorem eventually_prime : ∀ᶠ p in primeFilter, p.Prime :=
  Filter.Eventually.filter_mono inf_le_right (Filter.mem_principal_self _)

/--
Sufficient criterion for the Erdős 478 limit with adaptive balanced blocks.
For a positive block-length bound `H`, it suffices to have `H²/p → 0`, a
uniform bound on `N*H/p`, and `∑ D_j²/(pH) → 0`.  No duplicate hypothesis
remains: it follows from the unconditional factorial collision bounds.
-/
theorem erdos_478_of_adaptive_blocks (N H : ℕ → ℕ) (b : ℕ → ℕ → ℕ) (C : ℝ)
    (hp : ∀ᶠ p in primeFilter, BlockPartition p (N p) (H p) (b p))
    (hcount : ∀ᶠ p in primeFilter, (N p : ℝ) * (H p : ℝ) / p ≤ C)
    (hscale : Tendsto (fun p => (H p : ℝ) ^ 2 / p) primeFilter (𝓝 0))
    (hdisc : Tendsto (fun p =>
      (∑ j ∈ range (N p), blockDiscrepancy (p : ℝ) (factorialWord p) (b p) j ^ 2) /
        ((p : ℝ) * H p)) primeFilter (𝓝 0)) :
    Tendsto (fun p : ℕ => (((Finset.Ico 1 p).image (fun k => k.factorial % p)).card : ℝ) / p)
      primeFilter (𝓝 (1 - 1 / Real.exp 1)) :=
  factorial_image_of_adaptive_blocks primeFilter id N H b C eventually_prime hp hcount hscale hdisc

/-- The balanced criterion with the scale hypothesis written as `H / √p → 0`. -/
theorem erdos_478_of_adaptive_blocks_sqrt (N H : ℕ → ℕ) (b : ℕ → ℕ → ℕ) (C : ℝ)
    (hp : ∀ᶠ p in primeFilter, BlockPartition p (N p) (H p) (b p))
    (hcount : ∀ᶠ p in primeFilter, (N p : ℝ) * (H p : ℝ) / p ≤ C)
    (hscale : Tendsto (fun p => (H p : ℝ) / Real.sqrt (p : ℝ)) primeFilter (𝓝 0))
    (hdisc : Tendsto (fun p =>
      (∑ j ∈ range (N p), blockDiscrepancy (p : ℝ) (factorialWord p) (b p) j ^ 2) /
        ((p : ℝ) * H p)) primeFilter (𝓝 0)) :
    Tendsto (fun p : ℕ => (((Finset.Ico 1 p).image (fun k => k.factorial % p)).card : ℝ) / p)
      primeFilter (𝓝 (1 - 1 / Real.exp 1)) :=
  erdos_478_of_adaptive_blocks N H b C hp hcount
    (tendsto_sq_div_of_div_sqrt primeFilter id H hscale) hdisc

/-- Sufficient Erdős 478 criterion with weighted errors and no bound on the number of blocks. -/
theorem erdos_478_of_adaptive_blocks_weighted (N H : ℕ → ℕ) (b : ℕ → ℕ → ℕ)
    (hp : ∀ᶠ p in primeFilter, BlockPartition p (N p) (H p) (b p))
    (hpositive : ∀ᶠ p in primeFilter, ∀ j < N p, b p j < b p (j + 1))
    (hscale : Tendsto (fun p => (H p : ℝ) ^ 2 / p) primeFilter (𝓝 0))
    (hdisc : Tendsto (fun p =>
      (∑ j ∈ range (N p), blockDiscrepancy (p : ℝ) (factorialWord p) (b p) j ^ 2 /
        (blockLength (b p) j : ℝ)) / p) primeFilter (𝓝 0)) :
    Tendsto (fun p : ℕ => (((Finset.Ico 1 p).image (fun k => k.factorial % p)).card : ℝ) / p)
      primeFilter (𝓝 (1 - 1 / Real.exp 1)) :=
  factorial_image_of_adaptive_blocks_weighted primeFilter id N H b eventually_prime hp hpositive
    hscale hdisc

/-! ## Why a block-count or weighted hypothesis is needed -/

/-- Singleton blocks of an injective word have discrepancy `-j/q`. -/
theorem singleton_discrepancy (q : ℝ) (j : ℕ) :
    blockDiscrepancy q (id : ℕ → ℕ) id j = -(j : ℝ) / q := by
  have hs : previousSupport (id : ℕ → ℕ) id j = range j := by
    simp [previousSupport]
  have hb : blockIndices id j = {j} := by
    simp [blockIndices]
  have hnone : oldEntries (range j) ({j} : Finset ℕ) id = ∅ := by
    ext k
    simp [oldEntries]
    omega
  simp [blockDiscrepancy, discrepancy, hs, hb, hnone, div_eq_mul_inv, mul_comm]

/-- An injective word has no fresh duplicates in its singleton blocks. -/
theorem singleton_duplicates (j : ℕ) :
    blockDuplicates (id : ℕ → ℕ) id j = 0 := by
  have hs : previousSupport (id : ℕ → ℕ) id j = range j := by
    simp [previousSupport]
  have hb : blockIndices id j = {j} := by
    simp [blockIndices]
  simp [blockDuplicates, freshDuplicates, freshEntries, hs, hb]

/-- Any positive upper bound allows the singleton partition. -/
theorem singleton_partition (q H : ℕ) (hq : 0 < q) (hH : 0 < H) :
    BlockPartition q q H id := by
  refine ⟨hq, rfl, rfl, ?_, ?_⟩
  · intro j hj
    simp
  · intro j hj
    simp only [blockLength, id_eq, Nat.add_sub_cancel_left]
    omega

/-- For an injective word and singleton blocks, the sum of squared errors is at most `q`. -/
theorem singleton_sum_discrepancy_sq_le (q : ℕ) (hq : 0 < q) :
    (∑ j ∈ range q, blockDiscrepancy (q : ℝ) (id : ℕ → ℕ) id j ^ 2) ≤ q := by
  have hqreal : 0 < (q : ℝ) := by exact_mod_cast hq
  calc
    (∑ j ∈ range q, blockDiscrepancy (q : ℝ) (id : ℕ → ℕ) id j ^ 2) ≤
        ∑ j ∈ range q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [singleton_discrepancy, neg_div, neg_sq]
      have h0 : 0 ≤ (j : ℝ) / q := div_nonneg (Nat.cast_nonneg _) hqreal.le
      have h1 : (j : ℝ) / q ≤ 1 := by
        apply (div_le_one₀ hqreal).2
        exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hj)
      nlinarith [mul_nonneg h0 (show 0 ≤ 1 - (j : ℝ) / q by linarith)]
    _ = q := by simp

/--
A formal counterexample to the uncorrected unweighted criterion.  Take
`p = q = n³`, `H = n`, the injective word `x(k) = k`, and singleton blocks.
Then `H → ∞`, `H²/p → 0`, the sum of squared discrepancies is `o(pH)`,
and there are no duplicates, but the support density tends to `1` rather
than `1 - exp(-1)`.
-/
theorem singleton_counterexample :
    (∀ᶠ n : ℕ in atTop, BlockPartition (n ^ 3) (n ^ 3) n id) ∧
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / ((n ^ 3 : ℕ) : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      (∑ j ∈ range (n ^ 3),
        blockDiscrepancy (((n ^ 3 : ℕ) : ℝ)) (id : ℕ → ℕ) id j ^ 2) /
        (((n ^ 3 : ℕ) : ℝ) * n)) atTop (𝓝 0) ∧
    (∀ n : ℕ, ∑ j ∈ range (n ^ 3), blockDuplicates (id : ℕ → ℕ) id j = 0) ∧
    Tendsto (fun n : ℕ => (((range (n ^ 3)).image (id : ℕ → ℕ)).card : ℝ) /
      ((n ^ 3 : ℕ) : ℝ)) atTop (𝓝 1) ∧
    ¬ Tendsto (fun n : ℕ => (((range (n ^ 3)).image (id : ℕ → ℕ)).card : ℝ) /
      ((n ^ 3 : ℕ) : ℝ)) atTop (𝓝 (1 - Real.exp (-1))) := by
  have hevent : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_ge_atTop 1
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hscale : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / ((n ^ 3 : ℕ) : ℝ)) atTop (𝓝 0) := by
    apply hinv.congr'
    filter_upwards [hevent] with n hn
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    simp only [Nat.cast_pow]
    field_simp
  have hdisc : Tendsto (fun n : ℕ =>
      (∑ j ∈ range (n ^ 3),
        blockDiscrepancy (((n ^ 3 : ℕ) : ℝ)) (id : ℕ → ℕ) id j ^ 2) /
        (((n ^ 3 : ℕ) : ℝ) * n)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hinv
    · filter_upwards with n
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · filter_upwards [hevent] with n hn
      have hq : 0 < n ^ 3 := pow_pos hn _
      have hqne : ((n ^ 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
      have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
      calc
        (∑ j ∈ range (n ^ 3),
            blockDiscrepancy (((n ^ 3 : ℕ) : ℝ)) (id : ℕ → ℕ) id j ^ 2) /
            (((n ^ 3 : ℕ) : ℝ) * n) ≤
            ((n ^ 3 : ℕ) : ℝ) / (((n ^ 3 : ℕ) : ℝ) * n) :=
          div_le_div_of_nonneg_right (singleton_sum_discrepancy_sq_le (n ^ 3) hq)
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ = 1 / (n : ℝ) := by field_simp
  have himage : Tendsto (fun n : ℕ =>
      (((range (n ^ 3)).image (id : ℕ → ℕ)).card : ℝ) / ((n ^ 3 : ℕ) : ℝ)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent] with n hn
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    simp [hnne]
  refine ⟨?_, tendsto_natCast_atTop_atTop, hscale, hdisc, ?_, himage, ?_⟩
  · filter_upwards [hevent] with n hn
    exact singleton_partition (n ^ 3) n (pow_pos hn _) hn
  · intro n
    simp only [singleton_duplicates, Finset.sum_const_zero]
  · intro hbad
    have heq := tendsto_nhds_unique himage hbad
    have hpos := Real.exp_pos (-1)
    linarith

/--
The same counterexample can be indexed by prime moduli tending to infinity:
choose a prime `p_n ≥ n³` and take `q = p_n`, `H = n` and singleton blocks.
Thus primality of the modulus alone does not repair the missing block-count
hypothesis for arbitrary words.
-/
theorem singleton_counterexample_on_primes :
    ∃ p : ℕ → ℕ,
      (∀ n, (p n).Prime ∧ n ^ 3 ≤ p n) ∧
      Tendsto p atTop atTop ∧
      (∀ᶠ n : ℕ in atTop, BlockPartition (p n) (p n) n id) ∧
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / p n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ =>
        (∑ j ∈ range (p n), blockDiscrepancy (p n : ℝ) (id : ℕ → ℕ) id j ^ 2) /
          ((p n : ℝ) * n)) atTop (𝓝 0) ∧
      (∀ n : ℕ, ∑ j ∈ range (p n), blockDuplicates (id : ℕ → ℕ) id j = 0) ∧
      Tendsto (fun n : ℕ => (((range (p n)).image (id : ℕ → ℕ)).card : ℝ) /
        (p n : ℝ)) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n : ℕ => (((range (p n)).image (id : ℕ → ℕ)).card : ℝ) /
        (p n : ℝ)) atTop (𝓝 (1 - Real.exp (-1))) := by
  classical
  choose p hp using fun n : ℕ => Nat.exists_infinite_primes (n ^ 3)
  have hevent : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_ge_atTop 1
  have hpinf : Tendsto p atTop atTop := by
    apply Filter.tendsto_atTop_mono (fun n => (Nat.le_pow (a := n) (b := 3) (by decide)).trans
      (hp n).1) tendsto_id
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hscale : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / p n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ singleton_counterexample.2.2.1
    · filter_upwards with n
      exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    · filter_upwards [hevent] with n hn
      apply div_le_div_of_nonneg_left (sq_nonneg _) _ _
      · exact_mod_cast (pow_pos hn 3)
      · exact_mod_cast (hp n).1
  have hdisc : Tendsto (fun n : ℕ =>
      (∑ j ∈ range (p n), blockDiscrepancy (p n : ℝ) (id : ℕ → ℕ) id j ^ 2) /
        ((p n : ℝ) * n)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hinv
    · filter_upwards with n
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · filter_upwards [hevent] with n hn
      have hpne : (p n : ℝ) ≠ 0 := by exact_mod_cast (hp n).2.ne_zero
      have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
      calc
        (∑ j ∈ range (p n), blockDiscrepancy (p n : ℝ) (id : ℕ → ℕ) id j ^ 2) /
            ((p n : ℝ) * n) ≤ (p n : ℝ) / ((p n : ℝ) * n) :=
          div_le_div_of_nonneg_right (singleton_sum_discrepancy_sq_le (p n) (hp n).2.pos)
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ = 1 / (n : ℝ) := by field_simp
  have himage : Tendsto (fun n : ℕ => (((range (p n)).image (id : ℕ → ℕ)).card : ℝ) /
      (p n : ℝ)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr
    intro n
    have hpne : (p n : ℝ) ≠ 0 := by exact_mod_cast (hp n).2.ne_zero
    simp [hpne]
  refine ⟨p, (fun n => ⟨(hp n).2, (hp n).1⟩), hpinf, ?_,
    tendsto_natCast_atTop_atTop, hscale, hdisc, ?_, himage, ?_⟩
  · filter_upwards [hevent] with n hn
    exact singleton_partition (p n) n (hp n).2.pos hn
  · intro n
    simp only [singleton_duplicates, Finset.sum_const_zero]
  · intro hbad
    have heq := tendsto_nhds_unique himage hbad
    have hpos := Real.exp_pos (-1)
    linarith

end Erdos478.BlockCriterion
