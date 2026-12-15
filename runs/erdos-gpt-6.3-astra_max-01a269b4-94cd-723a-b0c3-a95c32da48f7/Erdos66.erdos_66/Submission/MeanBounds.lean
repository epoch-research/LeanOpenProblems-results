import Submission.Aggregate
import Submission.Evaluation
import Submission.PeriodCounts
import Submission.Sites
import Submission.NearApprox

/-! Mean estimates for ordinary and exceptional edges and for the two more distant ranges. -/
namespace Erdos66.Book
open Real Finset Filter

variable {B : Book} {q : Params} {a b : ℕ} {I : Finset ℕ}

/-- Reflect about the last index in `I`. This gives the same geometric tail
bound for both an integral and a real cutoff. -/
private lemma exp_tail {D : ℝ} (hI : ∀ a ∈ I, D ≤ (b:ℝ) - a) :
    ∑ a ∈ I, exp (((a:ℝ) - b) / 8) ≤ 10 * exp (-D / 8) := by
  rcases I.eq_empty_or_nonempty with rfl | h
  · rw [sum_empty]; positivity
  let m := I.max' h
  have hsub : I ⊆ range (m + 1) := fun a ha ↦
    mem_range.mpr (Nat.lt_succ_of_le (le_max' I a ha))
  have hm : D ≤ (b:ℝ) - m := hI _ (I.max'_mem h)
  have hr : exp (-1 / 8) ≤ 8 / 9 := by
    rw [neg_div, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [add_one_le_exp (1 / 8)]
  have hsum : ∑ i ∈ range (m + 1), exp (-1 / 8) ^ i ≤ 10 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 - exp (-1 / 8) by linarith only [hr])
    rw [geom_sum_mul_neg]
    linarith only [hr, pow_nonneg (exp_pos (-1 / 8)).le (m + 1)]
  calc
    _ ≤ ∑ a ∈ range (m + 1), exp (((a:ℝ) - b) / 8) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (exp_pos _).le
    _ ≤ ∑ i ∈ range (m + 1), exp (-1 / 8) ^ i * exp (-D / 8) := by
      rw [← sum_range_reflect]
      refine sum_le_sum fun i hi ↦ ?_
      rw [Nat.add_sub_cancel, Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi)), ← exp_nat_mul,
        ← exp_add, exp_le_exp]
      linarith only [hm]
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hsum (exp_pos _).le

private lemma cast_gap {r : ℕ} (hab : a ≤ b) (hr : r < b - a) : (r:ℝ) ≤ (b:ℝ) - a := by
  rw [← Nat.cast_sub hab]
  exact Nat.cast_le.mpr hr.le

/-- Uniform bound for all of the reference mass beyond the fixed near range. -/
theorem ideal_tail {q : Params} {b : ℕ} (I : Finset ℕ) (n : ℤ)
    (hI : ∀ a ∈ I, a ≤ b ∧ q.R < b - a) : ∑ a ∈ I, ideal a b n ≤ q.ε := by
  have hR := exp_tail (I := I) fun a ha ↦ cast_gap (hI a ha).1 (hI a ha).2
  calc
    _ ≤ ∑ a ∈ I, 10 * exp (((a:ℝ) - b) / 8) := by
      refine sum_le_sum fun a ha ↦ (ideal_le a b n).trans ?_
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
      linarith only [(Nat.cast_le (α := ℝ)).mpr (hI a ha).1]
    _ ≤ 10 * (10 * exp (-(q.R:ℝ) / 8)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hR (by norm_num)
    _ ≤ _ := by linarith only [q.far, q.hv', exp_pos (-(q.R:ℝ) / 8)]

/-- The fixed distance `R` is eventually absorbed both by `δ*b` and by the
logarithmic gap between `P b` and `exp b`. -/
private lemma near_single (q : Params) : ∀ᶠ b : ℕ in atTop, ∀ B : Book,
    B.Valid q b → B.Sites q b → ∀ a, q.Close a b → b - a ≤ q.R → ∀ τ p n,
    |B.mean τ q p none a b n - b * ideal a b n| ≤ 10000 * √q.δ * b := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp : 0 < 99/100 * q.α := mul_pos (by norm_num) q.hα
  filter_upwards [(Tendsto.const_mul_atTop q.hd ht).eventually_ge_atTop (q.R:ℝ),
    (Tendsto.const_mul_atTop hp ht).eventually_ge_atTop ((q.R:ℝ) - log q.δ)] with b hδ hP
  intro B v s a ha hR τ p n
  have hd : (b:ℝ) - a ≤ q.R := by
    rw [← Nat.cast_sub ha.1]
    exact Nat.cast_le.mpr hR
  have hw := v b (q.refl b)
  have hscale : (B.P b:ℝ) ≤ q.δ * exp a := by
    rw [← log_le_log_iff (Nat.cast_pos.mpr (B.P_pos b)) (mul_pos q.hd (exp_pos _)),
      log_mul q.hd.ne' (exp_pos _).ne', log_exp]
    linarith only [hw.topLo, hd, hP]
  have hnear : (1 - q.δ) * b ≤ a := by linarith only [hd, hδ]
  exact near_approx (n := n) ha.1 (B.P_pos b) hscale q.hd q.hd' hnear
    (v a ha).theta_pos hw.theta_pos (s.zone a ha p) (s.zone b (q.refl b) p)
    ((periods (v a ha)).flat τ n)

/-- Even when `P b` is larger than the earlier block, its term decays:
`5/8` of the block gap is at most `99/100 * α * b`. -/
private lemma rect_factor (v : B.Valid q b) (ha : q.Close a b) :
    (exp a + B.P b) * exp (-((a:ℝ) + b) / 2) ≤ 2 * exp (((a:ℝ) - b) / 8) := by
  rw [add_mul, two_mul, ← exp_add]
  apply add_le_add
  · rw [exp_le_exp]
    linarith only [(Nat.cast_le (α := ℝ)).mpr ha.1]
  · have hp : 0 < (B.P b:ℝ) := Nat.cast_pos.mpr (B.P_pos b)
    rw [← log_le_iff_le_exp (mul_pos hp (exp_pos _)), log_mul hp.ne' (exp_pos _).ne', log_exp]
    linarith only [ha.2, (v b (q.refl b)).topLo, mul_nonneg q.hα.le (Nat.cast_nonneg (α := ℝ) b)]

private lemma mean_upper (v : B.Valid q b) (s : B.Sites q b) (ha : q.Close a b)
    (τ : Table) (p f : Option Bool) (n : ℤ) (t : ℝ) (ht : 0 ≤ t)
    (hc : ∀ x, (pcount (B.P b) (B.test τ f a b n) x : ℝ) ≤ t * B.P b * B.θ a * B.θ b) :
    B.mean τ q p f a b n ≤ 2000 * t * b * exp (((a:ℝ) - b) / 8) := by
  refine (rect_upper (n := n) ha.1 (B.P_pos b) q.hd.le q.hd' (v a ha).theta_pos
    (v b (q.refl b)).theta_pos ht (s.zone a ha p) (s.zone b (q.refl b) p) hc).trans ?_
  rw [mul_assoc (1000 * t * b)]
  exact (mul_le_mul_of_nonneg_left (rect_factor v ha) (by positivity)).trans_eq (by ring)

private lemma bad_single (v : B.Valid q b) (s : B.Sites q b) (ha : q.Close a b)
    (τ : Table) (p : Option Bool) (n : ℤ) :
    B.mean τ q p (some true) a b n ≤ 4000 * (q.L:ℝ) * q.ρ * b := by
  have hr := q.hr
  refine (mean_upper v s ha τ p (some true) n (2 * (q.L:ℝ) * q.ρ) (by positivity)
    ((periods (v a ha)).exc τ n)).trans ?_
  have he : exp (((a:ℝ) - b) / 8) ≤ 1 := by
    rw [exp_le_one_iff]
    linarith only [(Nat.cast_le (α := ℝ)).mpr ha.1]
  exact (mul_le_of_le_one_right (by positivity) he).trans_eq (by ring)

private lemma far_single (v : B.Valid q b) (s : B.Sites q b) (ha : q.Close a b)
    (τ : Table) (n : ℤ) :
    B.mean τ q none none a b n ≤ 4000 * b * exp (((a:ℝ) - b) / 8) := by
  have hd := q.hd
  refine (mean_upper v s ha τ none none n (1 + q.δ) (by positivity)
    (fun x ↦ ((periods (v a ha)).flat τ n x).2)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [q.hd']) (Nat.cast_nonneg _)) (exp_pos _).le

private lemma outer_decay (q : Params) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ b : ℕ in atTop, 1000000 * exp (-(q.c * b) / 8) ≤ A := by
  have ht := (tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 8)
      (Tendsto.const_mul_atTop q.hc tendsto_natCast_atTop_atTop))).const_mul 1000000
  simp only [Function.comp_def, mul_zero, ← neg_div] at ht
  exact ht.eventually_le_const hA

private lemma good_le_full (s : B.Sites q b) (τ u : Table) (p : Option Bool)
    (I : Finset ℕ) (n : ℤ) :
    B.estimate τ u q p (some false) I b n B.prob ≤ B.estimate τ u q p none I b n B.prob := by
  rw [estimate_split]
  apply le_add_of_nonneg_right
  unfold estimate quadSum
  exact sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (s.bound i hi).1) (s.bound j hj).1

/-- The uniform errors on near blocks cost at most `R+1` copies. -/
private lemma near_sum_le (hI : Near q b I) {f : ℕ → ℝ} {K X : ℝ} (hK : 0 ≤ K)
    (hX : (q.R + 1:ℝ) * K ≤ X) (hf : ∀ a ∈ I, f a ≤ K * b) :
    ∑ a ∈ I, f a ≤ X * b := by
  have hcard : (#I:ℝ) ≤ (q.R + 1:ℝ) := by
    have hsub : I ⊆ Icc (b - q.R) b := fun a ha ↦ mem_Icc.mpr
      ⟨tsub_le_iff_tsub_le.mp (hI.2 a ha), (mem_neighborhood.mp (hI.1 ha)).1⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    exact_mod_cast show #I ≤ q.R + 1 by omega
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcard hK).trans hX)
    (Nat.cast_nonneg _)

/-- A common estimate for the middle and outer ranges, with the cutoff left free. -/
private lemma estimate_tail (v : B.Valid q b) (s : B.Sites q b) (τ u : Table) (n : ℤ)
    {D X : ℝ} (hI : I ⊆ neighborhood q b) (hD : ∀ a ∈ I, D ≤ (b:ℝ) - a)
    (hX : 1000000 * exp (-D / 8) ≤ X) :
    B.estimate τ u q none none I b n B.prob ≤ X * b := by
  rw [s.mean_eq hI]
  calc
    _ ≤ ∑ a ∈ I, 4000 * b * exp (((a:ℝ) - b) / 8) :=
      sum_le_sum fun a ha ↦ far_single v s (mem_neighborhood.mp (hI ha)) τ n
    _ ≤ 4000 * b * (10 * exp (-D / 8)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (exp_tail hD) (by positivity)
    _ = 40000 * exp (-D / 8) * b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hX, exp_pos (-D / 8)])
      (Nat.cast_nonneg _)

/-- Uniform mean bounds on all the graphs of a sufficiently large valid book. -/
theorem mean_bounds (q : Params) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ b : ℕ in atTop, ∀ B : Book, B.Valid q b → B.MeanOK q b A := by
  classical
  filter_upwards [sites q, near_single q, outer_decay q hA] with b hs hn houter
  intro B v
  have s := hs B v
  have hnear (τ u : Table) (p : Option Bool) (I : Finset ℕ) (n : ℤ) (hI : Near q b I) :
      |B.estimate τ u q p none I b n B.prob - b * ∑ a ∈ I, ideal a b n| ≤ q.ε * b := by
    rw [s.mean_eq hI.1, Finset.mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans
      (near_sum_le hI (K := 10000 * √q.δ) (by positivity) ?_ ?_)
    · rw [← mul_assoc]; exact q.err
    · intro a ha
      exact hn B v s a (mem_neighborhood.mp (hI.1 ha)) (hI.2 a ha) τ p n
  refine ⟨hnear, ?_, ?_, ?_, ?_⟩
  · intro τ u p I n hI
    have hsub : I ⊆ range (b + 1) := hI.1.trans (filter_subset ..)
    have hsum : ∑ a ∈ I, ideal a b n ≤ 100 :=
      (sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ ideal_nonneg a b n).trans (ideals_le b n)
    refine (good_le_full s τ u p I n).trans ?_
    have hb := Nat.cast_nonneg (α := ℝ) b
    linarith only [(abs_le.mp (hnear τ u p I n hI)).2, hb,
      mul_le_mul_of_nonneg_left hsum hb, mul_le_mul_of_nonneg_right q.he' hb]
  · intro τ u p I n hI
    rw [s.mean_eq hI.1]
    have hr := q.hr
    refine near_sum_le hI (K := 4000 * (q.L:ℝ) * q.ρ) (by positivity) ?_
      (fun a ha ↦ bad_single v s (mem_neighborhood.mp (hI.1 ha)) τ p n)
    calc
      _ = 4000 * (q.R + 1:ℝ) * q.L * q.ρ := by ring
      _ ≤ 100000 * (q.R + 1:ℝ) * (q.L + 1:ℝ) * q.ρ := by gcongr <;> linarith only
      _ ≤ q.U := q.excep
  · intro τ u I n hI
    exact estimate_tail v s τ u n hI.1 (fun a ha ↦ cast_gap
      (mem_neighborhood.mp (hI.1 ha)).1 (hI.2 a ha).1) q.far
  · intro τ u I n hI
    exact estimate_tail v s τ u n hI.1 (fun a ha ↦ (hI.2 a ha).2.le) houter

end Erdos66.Book
