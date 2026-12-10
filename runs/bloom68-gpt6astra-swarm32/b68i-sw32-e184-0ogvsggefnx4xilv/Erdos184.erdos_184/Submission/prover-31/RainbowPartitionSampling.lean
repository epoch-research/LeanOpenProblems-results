import Submission.RainbowHamilton

/-!
# Finite uniform sampling of disjoint certificates

Exact exponential moments for disjoint finite vertex sets, using only finite
counting. This is auxiliary support for `RainbowCliquePartition`, not a proof
of Erdős–Gallai.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped BigOperators Classical
open Finset

namespace RainbowPartitionSampling

variable {V A E : Type*} [Fintype V] [Fintype A]

/-- Exact counting for a prescribed set of coordinates. -/
theorem card_all_eq (T : Finset V) (a : A) :
    (univ.filter (fun f : V → A => ∀ v ∈ T, f v = a)).card =
      Fintype.card A ^ (Fintype.card V - T.card) := by
  classical
  have hf : univ.filter (fun f : V → A => ∀ v ∈ T, f v = a) =
      Fintype.piFinset (fun v => if v ∈ T then {a} else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h v
      by_cases hv : v ∈ T <;> simp [hv, h]
    · intro h v hv
      simpa [hv] using h v
  rw [hf, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_singleton, card_univ]
  rw [prod_ite]
  simp [filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ T)]

/-- The probability of prescribing all coordinates in a finite set. -/
theorem expect_all_eq (T : Finset V) (a : A) :
    (𝔼 f : V → A, if ∀ v ∈ T, f v = a then (1 : ℝ) else 0) =
      1 / (Fintype.card A : ℝ) ^ T.card := by
  classical
  have ha : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
  have ha0 : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  rw [Fintype.expect_eq_sum_div_card, sum_boole, card_all_eq]
  simp only [Fintype.card_fun, Nat.cast_pow]
  rw [← Nat.sub_add_cancel T.card_le_univ, pow_add]
  field_simp
  simp

/-- Number of certificates whose vertices all receive the distinguished label. -/
noncomputable def count (s : Finset E) (B : E → Finset V) (a : A) (f : V → A) : ℕ :=
  (s.filter (fun e => ∀ v ∈ B e, f v = a)).card

private theorem exp_count (s : Finset E) (B : E → Finset V)
    (a : A) (f : V → A) (t : ℝ) :
    Real.exp (t * count s B a f) =
      ∏ e ∈ s, ((Real.exp t - 1) * (if ∀ v ∈ B e, f v = a then (1 : ℝ) else 0) + 1) := by
  classical
  have hc : (count s B a f : ℝ) = ∑ e ∈ s,
      if ∀ v ∈ B e, f v = a then (1 : ℝ) else 0 := by simp [count]
  rw [hc, mul_sum, Real.exp_sum]
  apply prod_congr rfl
  intro e he
  split_ifs <;> simp

private theorem prod_boole (s : Finset E) (P : E → Prop) [DecidablePred P] :
    (∏ e ∈ s, if P e then (1 : ℝ) else 0) =
      if ∀ e ∈ s, P e then 1 else 0 := by
  classical
  by_cases h : ∀ e ∈ s, P e
  · rw [if_pos h]
    exact prod_eq_one (fun e he => if_pos (h e he))
  · rw [if_neg h]
    push Not at h
    obtain ⟨e, he, hP⟩ := h
    exact prod_eq_zero he (if_neg hP)

/-- Exact moment generating function for a family of pairwise disjoint
certificates, each using `r` vertices. -/
theorem expect_exp_count
    (s : Finset E) (B : E → Finset V) (r : ℕ)
    (hdisj : (s : Set E).PairwiseDisjoint B)
    (hcard : ∀ e ∈ s, (B e).card = r) (a : A) (t : ℝ) :
    (𝔼 f : V → A, Real.exp (t * count s B a f)) =
      (1 + (Real.exp t - 1) / (Fintype.card A : ℝ) ^ r) ^ s.card := by
  classical
  have hterm (u : Finset E) (hu : u ⊆ s) :
      (𝔼 f : V → A, ∏ e ∈ u,
        (Real.exp t - 1) * (if ∀ v ∈ B e, f v = a then (1 : ℝ) else 0)) =
        ((Real.exp t - 1) / (Fintype.card A : ℝ) ^ r) ^ u.card := by
    have hucard : (u.biUnion B).card = r * u.card := by
      rw [card_biUnion (fun e he d hd hne => hdisj (hu he) (hu hd) hne)]
      simp [sum_congr rfl (fun e he => hcard e (hu he)), Nat.mul_comm]
    have heq (f : V → A) :
        (∏ e ∈ u, (Real.exp t - 1) *
          (if ∀ v ∈ B e, f v = a then (1 : ℝ) else 0)) =
          (Real.exp t - 1) ^ u.card *
            (if ∀ v ∈ u.biUnion B, f v = a then (1 : ℝ) else 0) := by
      rw [prod_mul_distrib, prod_const, prod_boole]
      congr 1
      congr 1
      ext
      simp only [mem_biUnion]
      aesop
    simp_rw [heq]
    rw [← mul_expect, expect_all_eq, hucard, pow_mul, div_pow]
    ring
  simp_rw [exp_count, prod_add]
  simp only [prod_const_one, mul_one, expect_sum_comm]
  calc
    _ = ∑ u ∈ s.powerset, ((Real.exp t - 1) / (Fintype.card A : ℝ) ^ r) ^ u.card := by
      apply sum_congr rfl
      intro u hu
      exact hterm u (mem_powerset.mp hu)
    _ = _ := by
      simpa [add_comm] using
        sum_pow_mul_eq_add_pow ((Real.exp t - 1) / (Fintype.card A : ℝ) ^ r) 1 s

/-- A convenient exponential upper bound for the exact moment. -/
theorem expect_exp_count_le
    (s : Finset E) (B : E → Finset V) (r : ℕ)
    (hdisj : (s : Set E).PairwiseDisjoint B)
    (hcard : ∀ e ∈ s, (B e).card = r) (a : A) (t : ℝ) :
    (𝔼 f : V → A, Real.exp (t * count s B a f)) ≤
      Real.exp ((s.card : ℝ) * ((Real.exp t - 1) / (Fintype.card A : ℝ) ^ r)) := by
  classical
  rw [expect_exp_count s B r hdisj hcard]
  have ha : (1 : ℝ) ≤ Fintype.card A := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
  have hden : (1 : ℝ) ≤ (Fintype.card A : ℝ) ^ r := one_le_pow₀ ha
  have hbase : 0 ≤ 1 + (Real.exp t - 1) / (Fintype.card A : ℝ) ^ r := by
    have h : -(1 : ℝ) ≤ (Real.exp t - 1) / (Fintype.card A : ℝ) ^ r := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [Real.exp_pos t]
    linarith
  calc
    _ ≤ (Real.exp ((Real.exp t - 1) / (Fintype.card A : ℝ) ^ r)) ^ s.card :=
      pow_le_pow_left₀ hbase (by
        simpa [add_comm] using Real.add_one_le_exp
          ((Real.exp t - 1) / (Fintype.card A : ℝ) ^ r)) _
    _ = _ := by rw [← Real.exp_nat_mul]

/-- Finite exponential Markov inequality, formulated for an arbitrary event. -/
theorem expect_indicator_le_exp {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P] (X : Ω → ℝ) (b : ℝ)
    (hP : ∀ ω, P ω → b ≤ X ω) :
    (𝔼 ω, if P ω then (1 : ℝ) else 0) ≤
      Real.exp (-b) * (𝔼 ω, Real.exp (X ω)) := by
  rw [mul_expect]
  apply expect_le_expect
  intro ω hω
  by_cases h : P ω
  · rw [if_pos h, ← Real.exp_add]
    exact (Real.one_le_exp_iff).mpr (by linarith [hP ω h])
  · rw [if_neg h]
    positivity

/-- If the sum of bad-event probabilities is below one, some outcome avoids
all the bad events. -/
theorem exists_avoiding {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    (s : Finset ι) (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    (h : (∑ i ∈ s, 𝔼 ω, if P i ω then (1 : ℝ) else 0) < 1) :
    ∃ ω, ∀ i ∈ s, ¬ P i ω := by
  classical
  by_contra hn
  push Not at hn
  have hpoint (ω : Ω) : (1 : ℝ) ≤ ∑ i ∈ s, if P i ω then (1 : ℝ) else 0 := by
    obtain ⟨i, hi, hPi⟩ := hn ω
    calc
      (1 : ℝ) = if P i ω then 1 else 0 := by simp [hPi]
      _ ≤ ∑ j ∈ s, if P j ω then (1 : ℝ) else 0 :=
        single_le_sum (f := fun j => if P j ω then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hi
  have he := expect_le_expect (s := (univ : Finset Ω)) (fun ω _ => hpoint ω)
  simp only [expect_const, univ_nonempty, if_true, expect_sum_comm] at he
  linarith

/-- Fixed number of sampled parts; no optimization of constants is intended. -/
def partCount : ℕ := 1048576

/-- Common exponential tail bound used for vertex and matching counts. -/
noncomputable def decay (n : ℕ) : ℝ := Real.exp (-(n : ℝ) / 68719476736)

/-- Upper tail for a matching under independent uniform `partCount`-labeling. -/
theorem matching_upper_tail (s : Finset E) (B : E → Finset V)
    (hdisj : (s : Set E).PairwiseDisjoint B)
    (htwo : ∀ e ∈ s, (B e).card = 2)
    (hsize : s.card ≤ Fintype.card V) (a : Fin partCount) :
    (𝔼 f : V → Fin partCount,
      if (Fintype.card V : ℝ) / 34359738368 < count s B a f then (1 : ℝ) else 0) ≤
      decay (Fintype.card V) := by
  classical
  have hm := expect_exp_count_le s B 2 hdisj htwo a 1
  have hp := expect_indicator_le_exp
    (fun f : V → Fin partCount => (Fintype.card V : ℝ) / 34359738368 < count s B a f)
    (fun f => (count s B a f : ℝ)) ((Fintype.card V : ℝ) / 34359738368)
    (fun _ h => le_of_lt h)
  simp only [one_mul] at hm
  have hsz : (s.card : ℝ) ≤ Fintype.card V := by exact_mod_cast hsize
  have hnn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  calc
    _ ≤ Real.exp (-((Fintype.card V : ℝ) / 34359738368)) *
        Real.exp ((s.card : ℝ) * ((Real.exp 1 - 1) / (Fintype.card (Fin partCount) : ℝ) ^ 2)) :=
      hp.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
    _ ≤ decay (Fintype.card V) := by
      rw [← Real.exp_add, decay, Real.exp_le_exp]
      norm_num [partCount]
      nlinarith [Real.exp_one_lt_three, mul_nonneg (Nat.cast_nonneg s.card)
        (le_of_lt (sub_pos.mpr Real.exp_one_lt_three))]

/-- Lower tail for a vertex part in an independent uniform labeling. -/
theorem vertex_lower_tail (a : Fin partCount) :
    (𝔼 f : V → Fin partCount,
      if (count (univ : Finset V) (fun v => {v}) a f : ℝ) <
        (Fintype.card V : ℝ) / 4194304 then (1 : ℝ) else 0) ≤
      decay (Fintype.card V) := by
  classical
  have hdisj : ((univ : Finset V) : Set V).PairwiseDisjoint (fun v => ({v} : Finset V)) := by
    intro v _ w _ hvw
    simpa using hvw
  have hm := expect_exp_count_le (univ : Finset V) (fun v => {v}) 1 hdisj
    (by simp) a (-1)
  have hp := expect_indicator_le_exp
    (fun f : V → Fin partCount => (count univ (fun v => {v}) a f : ℝ) <
      (Fintype.card V : ℝ) / 4194304)
    (fun f => -(count univ (fun v => {v}) a f : ℝ))
    (-((Fintype.card V : ℝ) / 4194304)) (fun _ h => by linarith)
  simp only [neg_one_mul] at hm
  have he : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
    rw [Real.exp_neg]
    apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
    simpa using Real.exp_one_gt_two.le
  have hnn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  calc
    _ ≤ Real.exp (-(-((Fintype.card V : ℝ) / 4194304))) *
        Real.exp (((univ : Finset V).card : ℝ) *
          ((Real.exp (-1) - 1) / (Fintype.card (Fin partCount) : ℝ) ^ 1)) :=
      hp.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
    _ ≤ decay (Fintype.card V) := by
      rw [← Real.exp_add, decay, Real.exp_le_exp]
      norm_num [partCount]
      nlinarith [mul_nonneg hnn (sub_nonneg.mpr he)]

/-- A polynomial number of bad events is dominated by the common exponential
bound once the ambient number of vertices is sufficiently large. -/
theorem exists_threshold : ∃ n0 : ℕ, 134217728 ≤ n0 ∧
    ∀ n ≥ n0, (partCount : ℝ) * ((n : ℝ) ^ 2 + 1) * decay n < 1 := by
  have htwo := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ)
    (1 / 68719476736 : ℝ) (by norm_num)
  have hzero := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ)
    (1 / 68719476736 : ℝ) (by norm_num)
  have hlim : Filter.Tendsto
      (fun n : ℕ => (partCount : ℝ) * ((n : ℝ) ^ 2 + 1) * decay n)
      Filter.atTop (nhds 0) := by
    have h := ((htwo.add hzero).const_mul (partCount : ℝ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    convert h using 1 <;> simp only [Function.comp_def, Real.rpow_two, Real.rpow_zero,
      one_mul, add_zero, mul_zero]
    ext n
    simp only [decay]
    rw [show -(n : ℝ) / 68719476736 = -(1 / 68719476736 : ℝ) * n by ring]
    ring
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  exact ⟨max n0 134217728, le_max_right _ _, fun n hn => hn0 n ((le_max_left _ _).trans hn)⟩

end RainbowPartitionSampling
