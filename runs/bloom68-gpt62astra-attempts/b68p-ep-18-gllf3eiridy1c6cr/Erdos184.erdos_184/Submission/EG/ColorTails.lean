import Submission.EG.ColorUniform

/-!
# Multiplicative Chernoff bounds by finite counting

`Chernoff X μ` packages the exponential moment bound. Its one-sided estimates cost
`exp (-μ/8)` each; `outside` costs twice this. A factor-free two-sided estimate for
*every* positive `μ` would be false: the interval `[μ/2, 2μ]` need not contain an integer.
For `16 * log 2 ≤ μ`, `outside_of_large` absorbs the two into `exp (-μ/16)`.

`chernoff_hits` handles possibly different success rates on disjoint supports. The
single-color, palette-sampling, and matching instances require no independence proof
beyond (for a matching) disjointness of its endpoint pairs.
-/

namespace EG.Color
noncomputable section
open Finset
open scoped BigOperators

variable {Ω V K ι : Type*}

/-- The usual Poisson upper envelope on the moment generating function. -/
structure Chernoff [Fintype Ω] (X : Ω → ℝ) (μ : ℝ) : Prop where
  nonneg : 0 ≤ μ
  mgf_le (t : ℝ) : (𝔼 x, Real.exp (t * X x)) ≤ Real.exp (μ * (Real.exp t - 1))

/-- Failure of a factor-two estimate, with real (not rounded natural) thresholds. -/
def Outside (value μ : ℝ) : Prop := value < μ / 2 ∨ 2 * μ < value

namespace Chernoff
variable [Fintype Ω] {X : Ω → ℝ} {μ : ℝ} (h : Chernoff X μ)
include h

/-- Exponential Markov, for arbitrary signed tilt `t` and log-threshold `a`. -/
theorem bound (t a : ℝ) {P : Ω → Prop} (ha : ∀ x, P x → a ≤ t * X x) :
    prob P ≤ Real.exp (μ * (Real.exp t - 1) - a) := by
  rw [Real.exp_sub]
  exact (prob_le_expect_div _ (fun _ => (Real.exp_pos _).le) (Real.exp_pos a)
    (fun x hx => Real.exp_le_exp.mpr (ha x hx))).trans
      (div_le_div_of_nonneg_right (h.mgf_le t) (Real.exp_pos _).le)

theorem lower_half : prob (fun x => X x ≤ μ / 2) ≤ Real.exp (-μ / 8) := by
  have hlog : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  refine (h.bound (-Real.log 2) (-Real.log 2 * (μ / 2)) (fun x hx =>
    mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr (Real.log_nonneg (by norm_num))))).trans ?_
  apply Real.exp_le_exp.mpr
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  nlinarith [mul_le_mul_of_nonneg_right hlog h.nonneg]

/-- A useful stronger retained fraction, e.g. width `s/3` for two robust lanes. -/
theorem lower_two_thirds : prob (fun x => X x ≤ 2 * μ / 3) ≤ Real.exp (-μ / 32) := by
  have hlog : Real.log 2 ≤ 45 / 64 := by linarith [Real.log_two_lt_d9]
  refine (h.bound (-Real.log 2) (-Real.log 2 * (2 * μ / 3)) (fun x hx =>
    mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr (Real.log_nonneg (by norm_num))))).trans ?_
  apply Real.exp_le_exp.mpr
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  nlinarith [mul_le_mul_of_nonneg_right hlog h.nonneg]

/-- Use an upper bound `b` on the mean for **both** the threshold and the exponent.
This also gives a useful small probability at vertices with very small degree. -/
theorem upper_double_of_le {b : ℝ} (hb : μ ≤ b) :
    prob (fun x => 2 * b ≤ X x) ≤ Real.exp (-b / 8) := by
  have hlog : 9 / 16 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine (h.bound (Real.log 2) (Real.log 2 * (2 * b)) (fun x hx =>
    mul_le_mul_of_nonneg_left hx (Real.log_nonneg (by norm_num)))).trans ?_
  apply Real.exp_le_exp.mpr
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  nlinarith [mul_le_mul_of_nonneg_right hlog (h.nonneg.trans hb)]

theorem upper_double : prob (fun x => 2 * μ ≤ X x) ≤ Real.exp (-μ / 8) :=
  h.upper_double_of_le le_rfl

theorem outside : prob (fun x => Outside (X x) μ) ≤ 2 * Real.exp (-μ / 8) := by
  apply (prob_mono (Q := fun x => X x ≤ μ / 2 ∨ 2 * μ ≤ X x)
    (fun x hx => hx.imp le_of_lt le_of_lt)).trans
  exact (prob_or_le _ _).trans (by linarith [h.lower_half, h.upper_double])

theorem outside_of_large (hμ : 16 * Real.log 2 ≤ μ) :
    prob (fun x => Outside (X x) μ) ≤ Real.exp (-μ / 16) := by
  refine h.outside.trans ?_
  calc
    2 * Real.exp (-μ / 8) = Real.exp (Real.log 2 + -μ / 8) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Chernoff

section Product
variable [Fintype V] [DecidableEq V] [Fintype K] [Nonempty K]

/-- Exact exponential moment of the number of true tests on disjoint supports. -/
theorem mgf_hits (I : Finset ι) (D : ι → Finset V) (P : ι → (V → K) → Prop)
    (hd : (I : Set ι).PairwiseDisjoint D) (hP : ∀ i ∈ I, DependsOn (P i) (D i)) (t : ℝ) :
    (𝔼 c, Real.exp (t * (hits I P c : ℝ))) =
      ∏ i ∈ I, (1 + prob (P i) * (Real.exp t - 1)) := by
  classical
  let F (i : ι) (c : V → K) := Real.exp (t * (if P i c then 1 else 0))
  have he (c) : Real.exp (t * (hits I P c : ℝ)) = ∏ i ∈ I, F i c := by
    rw [hits, natCast_card_filter, Finset.mul_sum, Real.exp_sum]
  have hs (i) : (𝔼 c, F i c) = 1 + prob (P i) * (Real.exp t - 1) := by
    calc
      _ = 𝔼 c, (1 + (if P i c then 1 else 0) * (Real.exp t - 1)) := by
        apply expect_congr rfl
        intro c _
        by_cases hc : P i c <;> simp [F, hc]
      _ = _ := by rw [expect_add_distrib, ← Finset.expect_mul, Fintype.expect_const, prob]
  simp_rw [he]
  rw [expect_prod_of_disjoint I D F hd (fun i hi _ _ h => by simp only [F, hP i hi h])]
  exact prod_congr rfl fun i _ => hs i

/-- Chernoff for independent Bernoulli tests, without assuming identical marginals. -/
theorem chernoff_hits (I : Finset ι) (D : ι → Finset V) (P : ι → (V → K) → Prop)
    (hd : (I : Set ι).PairwiseDisjoint D) (hP : ∀ i ∈ I, DependsOn (P i) (D i)) :
    Chernoff (fun c => (hits I P c : ℝ)) (∑ i ∈ I, prob (P i)) := by
  refine ⟨sum_nonneg fun i _ => prob_nonneg (P i), fun t => ?_⟩
  rw [mgf_hits I D P hd hP, Finset.sum_mul, Real.exp_sum]
  apply prod_le_prod
  · intro i _
    nlinarith [prob_le_one (P i), mul_nonneg (prob_nonneg (P i)) (Real.exp_pos t).le]
  · intro i _
    simpa only [add_comm] using Real.add_one_le_exp (prob (P i) * (Real.exp t - 1))

/-- Equal-marginal version: e.g. probability `p²` per edge of a fixed matching. -/
theorem chernoff_hits_const (I : Finset ι) (D : ι → Finset V) (P : ι → (V → K) → Prop)
    (hd : (I : Set ι).PairwiseDisjoint D) (hP : ∀ i ∈ I, DependsOn (P i) (D i))
    {p : ℝ} (hp : ∀ i ∈ I, prob (P i) = p) :
    Chernoff (fun c => (hits I P c : ℝ)) (I.card * p) := by
  have he : ∑ i ∈ I, prob (P i) = I.card * p := (sum_congr rfl hp).trans (by simp)
  rw [← he]; exact chernoff_hits I D P hd hP

/-- Count in one palette group, i.e. a Bernoulli vertex sample of rate `#A/#K`. -/
def paletteCount (S : Finset V) (A : Finset K) (c : V → K) : ℕ := hits S (fun v c => c v ∈ A) c

/-- Count in one specified color. -/
def colorCount (S : Finset V) (a : K) (c : V → K) : ℕ := hits S (fun v c => c v = a) c

theorem expect_paletteCount (S : Finset V) (A : Finset K) :
    (𝔼 c, (paletteCount S A c : ℝ)) = S.card * rate A := by
  simp only [paletteCount, expect_hits, prob_mem, sum_const, nsmul_eq_mul]

theorem expect_colorCount (S : Finset V) (a : K) :
    (𝔼 c, (colorCount S a c : ℝ)) = S.card / (Fintype.card K : ℝ) := by
  simp only [colorCount, expect_hits, prob_eq_color, sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]

theorem chernoff_palette (S : Finset V) (A : Finset K) :
    Chernoff (fun c => (paletteCount S A c : ℝ)) (S.card * rate A) := by
  apply chernoff_hits_const S (fun v => {v}) _ _ (fun v _ => dependsOn_eval v (· ∈ A))
    (fun v _ => prob_mem v A)
  intro i _ j _ hij; simpa using hij

theorem chernoff_color (S : Finset V) (a : K) :
    Chernoff (fun c => (colorCount S a c : ℝ)) ((S.card : ℝ) / Fintype.card K) := by
  rw [div_eq_mul_one_div]
  apply chernoff_hits_const S (fun v => {v}) _ _ (fun v _ => dependsOn_eval v (· = a))
    (fun v _ => prob_eq_color v a)
  intro i _ j _ hij; simpa using hij

/-- Chernoff for the number of surviving edges in a fixed matching of distinct-end pairs. -/
theorem chernoff_matching (I : Finset ι) (x y : ι → V) (A : Finset K) (hne : ∀ i ∈ I, x i ≠ y i)
    (hd : (I : Set ι).PairwiseDisjoint fun i => ({x i, y i} : Finset V)) :
    Chernoff (fun c : V → K => (hits I (fun i c => c (x i) ∈ A ∧ c (y i) ∈ A) c : ℝ))
      (I.card * rate A ^ 2) := by
  apply chernoff_hits_const I _ _ hd _ (fun i hi => prob_both_mem A (hne i hi))
  intro i _ c d h
  dsimp only
  rw [h (x i) (by simp), h (y i) (by simp)]

/-- Count form for a fixed color. The total is `#K ^ #V`. -/
theorem card_color_lower (S : Finset V) (a : K) :
    ((univ.filter fun c => (colorCount S a c : ℝ) < S.card / (2 * (Fintype.card K : ℝ))).card : ℝ) ≤
      (Fintype.card K : ℝ) ^ Fintype.card V * Real.exp (-(S.card : ℝ) / (8 * Fintype.card K)) := by
  have h := (chernoff_color S a).lower_half
  have h' := card_le_of_prob_le ((prob_mono (P := fun c => (colorCount S a c : ℝ) <
    S.card / (2 * (Fintype.card K : ℝ))) (Q := fun c => (colorCount S a c : ℝ) ≤
    S.card / (Fintype.card K : ℝ) / 2) (fun _ hx => by simpa only [div_div, mul_comm] using hx.le)).trans h)
  simpa [Fintype.card_fun, div_div, mul_comm, neg_div] using h'

theorem card_color_upper (S : Finset V) (a : K) :
    ((univ.filter fun c => 2 * (S.card : ℝ) / Fintype.card K < colorCount S a c).card : ℝ) ≤
      (Fintype.card K : ℝ) ^ Fintype.card V * Real.exp (-(S.card : ℝ) / (8 * Fintype.card K)) := by
  have h := (chernoff_color S a).upper_double
  have h' := card_le_of_prob_le ((prob_mono (P := fun c => 2 * (S.card : ℝ) / Fintype.card K <
    colorCount S a c) (Q := fun c => 2 * ((S.card : ℝ) / Fintype.card K) ≤ colorCount S a c)
      (fun _ hx => by simpa only [mul_div_assoc] using hx.le)).trans h)
  simpa [Fintype.card_fun, div_div, mul_comm, neg_div] using h'

open scoped Classical in
/-- Count form for the union of the two tails; no lower bound on the size of the set. -/
theorem card_color_outside (S : Finset V) (a : K) :
    ((univ.filter fun c => Outside (colorCount S a c) (S.card / (Fintype.card K : ℝ))).card : ℝ) ≤
      (Fintype.card K : ℝ) ^ Fintype.card V * (2 * Real.exp (-(S.card : ℝ) / (8 * Fintype.card K))) := by
  simpa [Fintype.card_fun, div_div, mul_comm, neg_div] using
    card_le_of_prob_le (P := fun c => Outside (colorCount S a c) _) (chernoff_color S a).outside

open scoped Classical in
/-- Above a constant expected load the union of the two tails itself costs a single exponential. -/
theorem card_color_outside_of_large (S : Finset V) (a : K)
    (h : 16 * Real.log 2 ≤ S.card / (Fintype.card K : ℝ)) :
    ((univ.filter fun c => Outside (colorCount S a c) (S.card / (Fintype.card K : ℝ))).card : ℝ) ≤
      (Fintype.card K : ℝ) ^ Fintype.card V * Real.exp (-(S.card : ℝ) / (16 * Fintype.card K)) := by
  simpa [Fintype.card_fun, div_div, mul_comm, neg_div] using
    card_le_of_prob_le (P := fun c => Outside (colorCount S a c) _) ((chernoff_color S a).outside_of_large h)

/-- Union over **all colors** and all sets in an indexed family; there is no
independence assumption between the tests. -/
theorem prob_any_color_outside (I : Finset ι) (S : ι → Finset V) :
    prob (fun c : V → K => ∃ i ∈ I, ∃ a : K, Outside (colorCount (S i) a c)
      ((S i).card / (Fintype.card K : ℝ))) ≤
      ∑ i ∈ I, Fintype.card K * (2 * Real.exp (-((S i).card / (Fintype.card K : ℝ)) / 8)) := by
  refine (prob_exists_le_sum I _).trans (sum_le_sum fun i _ => ?_)
  simpa only [mem_univ, true_and, card_univ] using prob_exists_le_card_mul (univ : Finset K)
    (fun a c => Outside (colorCount (S i) a c) ((S i).card / (Fintype.card K : ℝ)))
    (fun a _ => (chernoff_color (S i) a).outside)

/-- Simultaneously balance every set in every color. -/
theorem exists_balanced_colors (I : Finset ι) (S : ι → Finset V)
    (h : ∑ i ∈ I, Fintype.card K * (2 * Real.exp (-((S i).card / (Fintype.card K : ℝ)) / 8)) < 1) :
    ∃ c : V → K, ∀ i ∈ I, ∀ a : K, (S i).card / (Fintype.card K : ℝ) / 2 ≤ (colorCount (S i) a c : ℝ) ∧
      (colorCount (S i) a c : ℝ) ≤ 2 * ((S i).card / (Fintype.card K : ℝ)) := by
  obtain ⟨c, hc⟩ := exists_not_of_prob_lt_one ((prob_any_color_outside (K := K) I S).trans_lt h)
  exact ⟨c, fun i hi a => ⟨le_of_not_gt fun h' => hc ⟨i,hi,a,Or.inl h'⟩,
    le_of_not_gt fun h' => hc ⟨i,hi,a,Or.inr h'⟩⟩⟩

/-- Simultaneously test an arbitrary indexed family of (ground set, palette group) pairs. -/
theorem prob_family_outside (I : Finset ι) (S : ι → Finset V) (A : ι → Finset K) :
    prob (fun c => ∃ i ∈ I, Outside (paletteCount (S i) (A i) c) ((S i).card * rate (A i))) ≤
      ∑ i ∈ I, 2 * Real.exp (-((S i).card * rate (A i)) / 8) :=
  (prob_exists_le_sum I _).trans (sum_le_sum fun i _ => (chernoff_palette (S i) (A i)).outside)

/-- Existence form with set-dependent error budgets (overlapping sets allowed). -/
theorem exists_balanced (I : Finset ι) (S : ι → Finset V) (A : ι → Finset K)
    (h : ∑ i ∈ I, 2 * Real.exp (-((S i).card * rate (A i)) / 8) < 1) :
    ∃ c : V → K, ∀ i ∈ I, (S i).card * rate (A i) / 2 ≤ (paletteCount (S i) (A i) c : ℝ) ∧
      (paletteCount (S i) (A i) c : ℝ) ≤ 2 * ((S i).card * rate (A i)) := by
  obtain ⟨c, hc⟩ := exists_not_of_prob_lt_one ((prob_family_outside I S A).trans_lt h)
  exact ⟨c, fun i hi => ⟨le_of_not_gt fun h' => hc ⟨i,hi,Or.inl h'⟩,
    le_of_not_gt fun h' => hc ⟨i,hi,Or.inr h'⟩⟩⟩

end Product
end
end EG.Color
