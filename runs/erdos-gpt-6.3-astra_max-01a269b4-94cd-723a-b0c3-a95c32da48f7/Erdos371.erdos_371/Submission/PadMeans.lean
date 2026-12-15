import Submission.PadLaws

/-! Bayes' identity for the auxiliary divisor and basic expectation rules. -/
noncomputable section
namespace ET.Pad
open Finset Real

variable {Q S : Finset ℕ}

lemma bayes_one {q : ℕ} (hq : 0 < q) (x : ℕ) (S : Finset ℕ) :
    factor q x * (if q ∈ S then bias x q else 1 - bias x q) =
      (if q ∈ S then prob q else 1 - prob q) *
        (if q ∈ S then if q ∣ x then (q:ℝ) else 0 else 1) := by
  have := A_pos
  unfold factor bias prob
  split_ifs <;> field_simp <;> ring

/-- Condition on the auxiliary divisor, or first sample the point with weight
`den` and then use its conditional divisor law `post`. -/
theorem joint (h : Safe Q) (hS : S ⊆ Q) (x : ℕ) :
    den Q x * post Q x S = prior Q S * (if period S ∣ x then (period S : ℝ) else 0) := by
  unfold den post prior coins
  rw [← prod_mul_distrib, prod_congr rfl fun q hq ↦ bayes_one (h.prime _ hq).pos x S,
    prod_mul_distrib]
  congr 1
  have e₁ : Q.filter (· ∈ S) = S := by
    ext i
    exact mem_filter.trans ⟨And.right, fun h ↦ ⟨hS h, h⟩⟩
  rw [prod_ite, e₁, prod_const_one, mul_one]
  by_cases hd : period S ∣ x
  · rw [if_pos hd, prod_ite_of_true ((period_dvd (h.sub hS)).mp hd), period, Nat.cast_prod]
  rw [if_neg hd, period_dvd (h.sub hS)] at *
  push Not at hd
  obtain ⟨q, hq, he⟩ := hd
  exact prod_eq_zero hq (if_neg he)

lemma avg_joint (h : Safe Q) (hS : S ⊆ Q) :
    avg (period Q) (fun x ↦ den Q x * post Q x S) = prior Q S := by
  have hT := (h.sub hS).pos
  have hp : Function.Periodic (fun x ↦ if period S ∣ x then (period S:ℝ) else 0) (period S) := by
    intro x; simp
  simp_rw [joint h hS]
  rw [mul_avg, avg_multiple hT h.pos (period_sub hS) hp, avg_dvd hT]
  have hne : (period S:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [mul_zero, add_zero, div_self hne, mul_one]

lemma mean_prior (h : Safe Q) (F : Finset ℕ → ℝ) :
    mean Q (fun _ S ↦ F S) = ∑ S ∈ Q.powerset, prior Q S * F S := by
  simp only [mean, mul_sum, ← mul_assoc, avg_sum, avg_mul]
  exact sum_congr rfl fun S hS ↦ by rw [avg_joint h (mem_powerset.mp hS)]

lemma mean_const (h : Safe Q) (c : ℝ) : mean Q (fun _ _ ↦ c) = c := by
  rw [mean_prior h (fun _ ↦ c), ← sum_mul, prior_sum, one_mul]

lemma mean_mono (h : Safe Q) {F G : ℕ → Finset ℕ → ℝ}
    (hFG : ∀ x, ∀ S ∈ Q.powerset, F x S ≤ G x S) : mean Q F ≤ mean Q G := by
  refine avg_mono fun x _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun S hS ↦ ?_) (den_pos h x).le
  exact mul_le_mul_of_nonneg_left (hFG x S hS) (post_nonneg Q x S)

lemma mean_congr {F G : ℕ → Finset ℕ → ℝ}
    (hFG : ∀ x, ∀ S ∈ Q.powerset, F x S = G x S) : mean Q F = mean Q G := by
  refine avg_congr fun x _ ↦ congrArg (den Q x * ·) ?_
  exact sum_congr rfl fun S hS ↦ by rw [hFG x S hS]

lemma mean_add (Q : Finset ℕ) (F G : ℕ → Finset ℕ → ℝ) :
    mean Q (fun x S ↦ F x S + G x S) = mean Q F + mean Q G := by
  simp only [mean, mul_add, sum_add_distrib, avg_add]

lemma mul_mean (Q : Finset ℕ) (c : ℝ) (F : ℕ → Finset ℕ → ℝ) :
    mean Q (fun x S ↦ c * F x S) = c * mean Q F := by
  simp only [mean, mul_left_comm _ c, ← mul_sum, mul_avg]

lemma mean_nonneg (h : Safe Q) {F : ℕ → Finset ℕ → ℝ}
    (hF : ∀ x, ∀ S ∈ Q.powerset, 0 ≤ F x S) : 0 ≤ mean Q F := by
  exact (mean_const h 0).symm.le.trans (mean_mono h hF)

lemma pair_const (h : Safe Q) (c : ℝ) : pair Q (fun _ ↦ c) = c := by
  simp only [pair, ← sum_mul, post_sum, one_mul, mean_const h]

lemma pair_mono (h : Safe Q) {F G : ℝ → ℝ} (hFG : ∀ x, F x ≤ G x) : pair Q F ≤ pair Q G := by
  refine mean_mono h fun x S _ ↦ sum_le_sum fun T _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hFG _) (post_nonneg Q x T)

lemma pair_add (Q : Finset ℕ) (F G : ℝ → ℝ) :
    pair Q (fun x ↦ F x + G x) = pair Q F + pair Q G := by
  simp only [pair, mul_add, sum_add_distrib, mean_add]

lemma mul_pair (Q : Finset ℕ) (c : ℝ) (F : ℝ → ℝ) :
    pair Q (fun x ↦ c * F x) = c * pair Q F := by
  simp only [pair, mul_left_comm _ c, ← mul_sum, mul_mean]

lemma pair_nonneg (h : Safe Q) {F : ℝ → ℝ} (hF : ∀ x, 0 ≤ F x) : 0 ≤ pair Q F :=
  (pair_const h 0).symm.le.trans (pair_mono h hF)

lemma pair_sum {ι : Type*} (Q : Finset ℕ) (I : Finset ι) (F : ι → ℝ → ℝ) :
    pair Q (fun x ↦ ∑ i ∈ I, F i x) = ∑ i ∈ I, pair Q (F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [pair, mean, avg]
  | @insert i I hi ih =>
    simp only [sum_insert hi, pair_add, ih]

end ET.Pad
