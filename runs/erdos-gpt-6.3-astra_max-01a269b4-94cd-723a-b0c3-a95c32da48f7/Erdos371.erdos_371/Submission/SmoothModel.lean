import Submission.Setup
import Submission.Primes
import Submission.SMApprox

/-!
# A centered short divisor model for the smooth indicator

Approximate the uncentered indicator on both `(0,X]` and `(0,CX]`. Counting
multiples on the first interval introduces an error of at most one per divisor.
Thus the model's constant term approximates the empirical centering constant,
and is itself uniformly bounded.
-/

noncomputable section
namespace ET
open Finset Filter
namespace SM

def offset (s : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ d ∈ s, w d * (1 / (d:ℝ))

lemma divSum_eq (s : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :
    divSum s w n = raw s w n - offset s w := by
  simp only [divSum, raw, offset, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_filter]

/-- The discrepancy of the sum from its predicted mean is at most the support size. -/
lemma sum_raw_error {s : Finset ℕ} {w : ℕ → ℝ} (hs : ∀ d ∈ s, 0 < d ∧ |w d| ≤ 1)
    {X : ℝ} (hX : 0 ≤ X) :
    |(∑ n ∈ box 0 X, raw s w n) - X * offset s w| ≤ s.card := by
  simp only [raw, sum_filter, offset, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (d : ℕ) (hd : d ∈ s) :
      |(∑ n ∈ box 0 X, if d ∣ n then w d else 0) - X * (w d * (1/(d:ℝ)))| ≤ 1 := by
    rw [EP.sum_multiples (hs d hd).1 X (fun _ ↦ w d), sum_const, nsmul_eq_mul, EP.card_box,
      mul_left_comm X (w d), mul_one_div, mul_comm _ (w d), ← mul_sub, abs_mul]
    refine mul_le_one₀ (hs d hd).2 (abs_nonneg _) ?_
    have hq : 0 ≤ X/(d:ℝ) := by positivity
    rw [abs_sub_le_iff]
    constructor <;> linarith only [Nat.floor_le hq, Nat.lt_floor_add_one (X/(d:ℝ))]
  simpa only [sum_const, nsmul_eq_mul, mul_one] using sum_le_sum h

lemma offset_approx {X y : ℕ} (hX : 0 < (X:ℝ)) {s : Finset ℕ} {w : ℕ → ℝ} {δ : ℝ}
    (hs : ∀ d ∈ s, 0 < d ∧ |w d| ≤ 1) (hc : (s.card:ℝ) ≤ δ*X)
    (he : (∑ n ∈ box 0 X, |smooth y n - raw s w n|) ≤ δ*X) :
    |avg X (smooth y) - offset s w| ≤ 2*δ := by
  have hbox : Ioc 0 X = box 0 (X:ℝ) := by simp [box]
  rw [avg, hbox, div_sub' hX.ne', abs_div, abs_of_pos hX, div_le_iff₀ hX]
  refine (abs_sub_le _ (∑ n ∈ box 0 X, raw s w n) _).trans ?_
  rw [← sum_sub_distrib]
  calc
    _ ≤ δ*X + δ*X := add_le_add ((abs_sum_le_sum_abs _ _).trans he)
      ((sum_raw_error hs hX.le).trans hc)
    _ = _ := by ring

lemma avg_smooth_bound {X : ℕ} (hX : 0 < (X:ℝ)) (y : ℕ) : |avg X (smooth y)| ≤ 1 := by
  rw [avg, abs_div, abs_of_pos hX, div_le_iff₀ hX, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.sub_zero] using
    (sum_le_sum (s := Ioc 0 X) fun n _ ↦ abs_smooth y n)

lemma centered_error {X y : ℕ} {s : Finset ℕ} {w : ℕ → ℝ} {δ N : ℝ} (hN : 0 ≤ N)
    (ho : |avg X (smooth y) - offset s w| ≤ 2*δ)
    (he : (∑ n ∈ box 0 N, |smooth y n - raw s w n|) ≤ δ*N) :
    (∑ n ∈ box 0 N, |centered X y n - divSum s w n|) ≤ 3*δ*N := by
  have h (n : ℕ) : |centered X y n - divSum s w n| ≤
      |smooth y n - raw s w n| + |avg X (smooth y) - offset s w| := by
    rw [centered, divSum_eq, sub_sub_sub_comm]
    exact abs_sub _ _
  refine (sum_le_sum (fun n _ ↦ h n)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, EP.card_box]
  calc
    _ ≤ δ*N + N*(2*δ) := add_le_add he (mul_le_mul (Nat.floor_le hN) ho (abs_nonneg _) hN)
    _ = _ := by ring

end SM

open SM in
/-- For thresholds at least `X^a`, the centered smooth indicator admits a uniformly
bounded divisor model, of power-saving length, on any fixed dilate of `(0,X]`. -/
theorem smooth_model (a : ℝ) (ha : 0 < a) : ∃ B : ℝ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε →
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ C : ℝ, 0 < C → ∀ᶠ X : ℕ in Filter.atTop,
    ∀ y : ℕ, (X:ℝ)^a ≤ y → ∃ (s : Finset ℕ) (w : ℕ → ℝ),
    (∀ d ∈ s, 0 < d ∧ (d:ℝ) ≤ (X:ℝ)^(1-b) ∧ (∀ p : ℕ, p.Prime → p ∣ d → y < p) ∧ |w d| ≤ 1) ∧
    (∀ n ∈ box 0 (C*X), |divSum s w n| ≤ B) ∧
    (∑ n ∈ box 0 (C*X), |centered X y n - divSum s w n|) ≤ ε * (C*X) := by
  refine ⟨bound a + 3, by linarith only [bound_pos a], ?_⟩
  intro ε hε
  let δ := min 1 (ε/3)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : 3*δ ≤ ε := by linarith only [show δ ≤ ε/3 from min_le_right _ _]
  obtain ⟨b, hb, hb₁, h⟩ := raw_model a ha δ hδ
  refine ⟨b, hb, hb₁, ?_⟩
  intro C hC
  have hnat : Tendsto (fun X : ℕ ↦ (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (h C hC), hnat.eventually (h 1 zero_lt_one)] with X hM hOne
  obtain ⟨hX, hT, hM⟩ := hM
  intro y hy
  obtain ⟨hbnd, he⟩ := hM y hy
  have h1 := (hOne.2.2 y hy).2
  rw [one_mul] at h1
  let s := support y ((X:ℝ)^(1-b))
  have hc : (s.card:ℝ) ≤ δ*X := (support_card y (by positivity)).trans hT
  have ho : |avg X (smooth y) - offset s weight| ≤ 2*δ :=
    offset_approx hX (fun _ hd ↦ ⟨(support_spec hd).1, (support_spec hd).2.2.2⟩) hc h1
  refine ⟨s, weight, fun _ hd ↦ support_spec hd, ?_, ?_⟩
  · have ho' : |offset s weight| ≤ 3 := by
      rw [← sub_sub_cancel (avg X (smooth y)) (offset s weight)]
      refine (abs_sub _ _).trans ?_
      linarith only [avg_smooth_bound hX y, ho, hδ₁]
    intro n hn
    rw [divSum_eq]
    exact (abs_sub _ _).trans (add_le_add (hbnd n hn) ho')
  · have hN : 0 ≤ C*X := by positivity
    exact (centered_error hN ho he).trans (mul_le_mul_of_nonneg_right hδε hN)

end ET
