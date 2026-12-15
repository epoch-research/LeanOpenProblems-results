import Submission.TransferSetup

/-!
# Averaging the sliding window

Only the two ends of the averaging interval contribute to the error from
translating an edge. The joint density bounds this error independently of the
origin and of the two one-bounded tests.
-/
noncomputable section
namespace ET.SW
open Finset Pad Transfer

lemma mark_bound {p : ℕ} (hp : 0 < p) (n : ℕ) : |mark p n| ≤ 1 := by
  have h₀ : 0 ≤ 1 / (p:ℝ) := by positivity
  have h₁ : 1 / (p:ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hp) (Nat.cast_nonneg _)
  unfold mark
  split
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact sub_le_self _ h₀
  · rwa [zero_sub, abs_neg, abs_of_nonneg h₀]

lemma term_bound {P Q S : Finset ℕ} {u : Cutoff} {J k p : ℕ} {B δ : ℝ} {f g : ℕ → ℝ}
    (h : Ready P Q u J k B δ) (hp : p ∈ P) (hs : S ∈ Q.powerset)
    (hf : OneBounded f) (hg : OneBounded g) (n : ℕ) :
    |term Q u f g p S n| ≤ prior Q S * period S := by
  have hu (x : ℕ) : |u x S| ≤ 1 := by
    rw [abs_of_nonneg (h.range x S).1]
    exact (h.range x S).2
  have drop {x y : ℝ} (hy : |y| ≤ 1) : |x*y| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hy
  rw [term, atom]
  refine (drop (hu _)).trans ?_
  refine (drop (hu _)).trans ?_
  refine (drop (hg _)).trans ?_
  refine (drop (hf _)).trans ?_
  refine (drop (mark_bound (h.prime p hp).pos _)).trans ?_
  rw [joint h.safe (mem_powerset.mp hs)]
  have := prior_nonneg Q S
  split
  · exact (abs_of_nonneg (by positivity)).le
  · rw [mul_zero, abs_zero]
    positivity

/-- Split the sum of length `i+X` in both orders. This works even if `i > X`. -/
lemma shift_bound {F : ℕ → ℝ} {M : ℝ} (hF : ∀ n, |F n| ≤ M) (X i : ℕ) :
    |avg X (fun n ↦ F (n+i)) - avg X F| ≤ i * (2*M) / X := by
  have eq : (∑ n ∈ range X, F (n+1)) - ∑ n ∈ range X, F (n+1+i) =
      (∑ n ∈ range i, F (n+1)) - ∑ n ∈ range i, F (X+n+1) := by
    have h := sum_range_add (fun n ↦ F (n+1)) i X
    rw [Nat.add_comm i X, sum_range_add] at h
    simp_rw [Nat.add_assoc i, Nat.add_comm i] at h
    exact sub_eq_sub_iff_add_eq_add.mpr h
  rw [abs_sub_comm, PD.avg_range, PD.avg_range, ← sub_div, eq, abs_div, Nat.abs_cast,
    ← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans ?_) (by positivity)
  calc
    _ ≤ ∑ _ ∈ range i, (M+M) := sum_le_sum fun n _ ↦
      (abs_sub _ _).trans (add_le_add (hF _) (hF _))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, two_mul]

/-- Boundary cost for one edge before division by the interval length. -/
def boundary (j d : ℕ) (M : ℝ) : ℝ :=
  coefficient j d * ∑ i ∈ range (width j - d), i * (2*M)

lemma window_bound {j d : ℕ} {F : ℕ → ℝ} {M : ℝ} (hd : d < width j)
    (hF : ∀ n, |F n| ≤ M) (X : ℕ) :
    |coefficient j d * (∑ i ∈ range (width j - d), avg X (fun n ↦ F (n+i))) -
      ((2:ℝ)^j / d) * avg X F| ≤ boundary j d M / X := by
  have hn : ((width j - d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hd).ne'
  have hc : 0 ≤ coefficient j d := by unfold coefficient; positivity
  have norm : coefficient j d * (∑ _ ∈ range (width j - d), avg X F) =
      ((2:ℝ)^j / d) * avg X F := by
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, coefficient, div_mul_cancel₀ _ hn]
  rw [← norm, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg hc, boundary,
    mul_div_assoc, sum_div]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans ?_) hc
  exact sum_le_sum fun i _ ↦ shift_bound hF X i

end ET.SW

namespace ET.Transfer
open Finset Pad Filter

theorem sliding_limit {P Q : Finset ℕ} {u : Cutoff} {J k : ℕ} {B δ : ℝ}
    (h : Ready P Q u J k B δ) (j l : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (a : ℕ) (f g : ℕ → ℝ), OneBounded f → OneBounded g →
      |avg X (fun n ↦ sliding P Q u j l f g (a+n)) -
       avg X (fun n ↦ grouped P Q u j l f g (a+n))| ≤ ε := by
  let C := ∑ p ∈ P, ∑ S ∈ active Q j l p, SW.boundary j (step p S) (prior Q S * period S)
  have hC : ∀ᶠ X : ℕ in atTop, C / X < ε :=
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds he)
  filter_upwards [hC] with X hX
  intro a f g hf hg
  refine le_trans ?_ hX.le
  simp only [sliding, grouped, avg_sum, mul_avg, ← sum_sub_distrib, C, sum_div]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp ↦ ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun S hs ↦ ?_)
  simpa only [Nat.add_assoc] using SW.window_bound (step_lt_width h hp hs)
    (F := fun n ↦ term Q u f g p S (a+n)) (fun n ↦ SW.term_bound h hp (mem_active hs) hf hg (a+n)) X

end ET.Transfer
