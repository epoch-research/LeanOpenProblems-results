import Submission.LadderSetup
import Submission.SmoothModel

/-!
# Bounded stable functions for the tone estimates

The smooth indicator after centering is already one-bounded. For a divisor
model bounded by `B` on the interval in question, divide by `B` and clip to
`[-1,1]` globally. This preserves stability and does not change the normalized
function on the interval.
-/

noncomputable section
namespace ET.ST
open Finset

lemma centered_bounded (X y : ℕ) : OneBounded (centered X y) := by
  have h₀ : 0 ≤ avg X (smooth y) := by
    refine div_nonneg (sum_nonneg fun n _ ↦ ?_) (Nat.cast_nonneg _)
    unfold smooth
    split <;> simp
  have h₁ : avg X (smooth y) ≤ 1 := by
    by_cases hX : X = 0
    · simp [hX, avg]
    exact (le_abs_self _).trans (SM.avg_smooth_bound (by positivity) y)
  intro n
  rw [centered, abs_sub_le_iff, smooth]
  split <;> constructor <;> linarith

lemma centered_stable (X y : ℕ) : Stable y (centered X y) := by
  intro p hp hpy n
  by_cases hn : n = 0
  · rw [hn, mul_zero]
  have hp' := Nat.cast_le.mp hpy
  simp only [centered, smooth, Nat.maxPrimeFac_mul hp.ne_zero hn,
    hp.maxPrimeFac_eq_self, max_le_iff, hp', true_and]

/-- Rough divisors are coprime to every positive integer at most `y`. -/
lemma coprime_of_rough {y d q : ℕ} (hd : ∀ p : ℕ, p.Prime → p ∣ d → y < p)
    (hq : 0 < q) (hqy : q ≤ y) : d.Coprime q :=
  Nat.coprime_of_dvd fun p hp hpd hpq ↦
    (hd p hp hpd).not_ge ((Nat.le_of_dvd hq hpq).trans hqy)

def clip (B : ℝ) (f : ℕ → ℝ) (n : ℕ) := max (-1) (min 1 (f n / B))

lemma clip_bounded (B : ℝ) (f : ℕ → ℝ) : OneBounded (clip B f) := fun _ ↦
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clip_stable {s : Finset ℕ} {y : ℕ}
    (hs : ∀ d ∈ s, ∀ p : ℕ, p.Prime → p ∣ d → y < p)
    {R : ℝ} (hR : R ≤ y) (B : ℝ) (w : ℕ → ℝ) : Stable R (clip B (divSum s w)) := by
  intro p hp hpy n
  have he : divSum s w (p*n) = divSum s w n := by
    refine sum_congr rfl fun d hd ↦ ?_
    simp only [(coprime_of_rough (hs d hd) hp.pos (Nat.cast_le.mp (hpy.trans hR))).dvd_mul_left]
  rw [clip, he, clip]

lemma mul_clip_sum {B : ℝ} (hB : 0 < B) {s : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ n ∈ s, |f n| ≤ B) (g : ℕ → ℂ) :
    (B:ℂ) * (∑ n ∈ s, (clip B f n:ℂ) * g n) = ∑ n ∈ s, (f n:ℂ) * g n := by
  rw [mul_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  have h : |f n / B| ≤ 1 := by rw [abs_div, abs_of_pos hB, div_le_one hB]; exact hf n hn
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rw [clip, min_eq_right hu, max_eq_right hl, ← mul_assoc, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ hB.ne']

lemma clip_saving {B : ℝ} (hB : 1 ≤ B) {s : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ n ∈ s, |f n| ≤ B) (N : ℝ) (z : ℂ) (t : ℤ) :
    ‖scaled N s (twist (clip B f) z) t‖ ≤ ‖scaled N s (twist f z) t‖ := by
  have hB₀ := zero_lt_one.trans_le hB
  refine (le_mul_of_one_le_left (norm_nonneg _) hB).trans_eq ?_
  nth_rw 1 [← Complex.norm_of_nonneg hB₀.le]
  rw [← norm_mul]
  simp only [scaled, dp, twist, mul_div_assoc', mul_assoc, mul_clip_sum hB₀ hf]

/-- The error in replacing `f` by a model `m` in a pairing only costs the ℓ¹ error. -/
lemma model_bound {B E : ℝ} (hB : 0 < B) {s : Finset ℕ} {f m : ℕ → ℝ}
    (hm : ∀ n ∈ s, |m n| ≤ B) (he : (∑ n ∈ s, |f n - m n|) ≤ E)
    {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖∑ n ∈ s, (f n:ℂ) * g n‖ ≤ E + B * ‖∑ n ∈ s, (clip B m n:ℂ) * g n‖ := by
  nth_rw 1 [← Complex.norm_of_nonneg hB.le]
  rw [← norm_mul, mul_clip_sum hB hm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ le_rfl)
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun n _ ↦ ?_).trans he
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg n)

end ET.ST
