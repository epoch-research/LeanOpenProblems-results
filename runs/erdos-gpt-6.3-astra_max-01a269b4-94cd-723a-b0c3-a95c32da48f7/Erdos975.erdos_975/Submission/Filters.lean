import Submission.Fejer

/-! # Localized trigonometric filters with prescribed spectral zeros

Symmetric translations multiply the harmonic of order `n` by a cosine. Applying
one such difference twice preserves positivity in frequency space. We keep
track of a nonzero margin in physical space to allow any finite set of zeros.
-/

noncomputable section
open Finset Real
namespace Erdos975
namespace Filters

variable {k : ℝ} {u : ℕ → ℝ}

private def kernel (k : ℝ) (R : ℕ) (u : ℕ → ℝ) := comb k R (u 0) (fun j => u (j+1))

private def angle (k s : ℝ) (n : ℕ) := (n * (2*π) / k) * s

private def diff (k s b : ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  2 * (cos (angle k s n) - b) * u n

private lemma shift (k s b : ℝ) (u : ℕ → ℝ) (R : ℕ) (x : ℝ) :
    kernel k R (diff k s b u) x =
    kernel k R u (x+s) + kernel k R u (x-s) - 2*b*kernel k R u x := by
  unfold kernel comb
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  have he : (∑ j ∈ range l, diff k s b u (j+1) * tone k j x) =
      (∑ j ∈ range l, u (j+1) * tone k j (x+s)) +
      (∑ j ∈ range l, u (j+1) * tone k j (x-s)) -
      2*b*(∑ j ∈ range l, u (j+1) * tone k j x) := by
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold diff angle tone
    rw [mul_add _ x s,mul_sub _ x s,cos_add,cos_sub]
    ring
  rw [he]
  simp only [diff,angle,Nat.cast_zero,zero_mul,zero_div,cos_zero]
  ring

private def Localized (k : ℝ) (u : ℕ → ℝ) (y : ℝ) : Prop :=
  ∃ M > (0:ℝ), ∀ R : ℕ, ∀ x ∈ Set.Icc y (k-y), |kernel k R u x| ≤ M

private lemma Localized.diff {y s : ℝ} (h : Localized k u y) (hs : 0 < s) (b : ℝ) :
    Localized k (diff k s b u) (y+s) := by
  obtain ⟨M,hM,h⟩ := h
  refine ⟨M+M+|2*b| * M,by positivity,?_⟩
  rintro R x ⟨hx,hx'⟩
  rw [shift]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (h R _ ⟨by linarith,by linarith⟩) (h R _ ⟨by linarith,by linarith⟩))) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h R _ ⟨by linarith, by linarith⟩) (abs_nonneg _)

private lemma separate (hk : 3 ≤ k) {y : ℝ} (hy : y < 1/2) {i t : ℕ} (hit : t ≠ i) :
    ∃ s > (0 : ℝ), y+s+s < 1/2 ∧ cos (angle k s t) ≠ cos (angle k s i) := by
  have hk' : 0 < k := by linarith
  let r : ℝ := (t:ℝ) + i + 1
  have hr : 0 < r := by unfold r; positivity
  let s := min ((1/2-y)/3) (k/(2*r))
  have hs : 0 < s := lt_min (by linarith) (by positivity)
  refine ⟨s,hs,by linarith [show s ≤ (1/2-y)/3 from min_le_left _ _],?_⟩
  have hsr := (le_div_iff₀ (by positivity : 0 < 2*r)).mp (show s ≤ k/(2*r) from min_le_right _ _)
  have h (j : ℕ) (hj : (j:ℝ) ≤ r) : angle k s j ∈ Set.Icc (0:ℝ) π := by
    unfold angle
    refine ⟨by positivity,?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ hk']
    have h' : (j:ℝ)*2*s ≤ k := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h' pi_pos.le]
  intro he
  have ha := strictAntiOn_cos.injOn (h t (by unfold r; linarith)) (h i (by unfold r; linarith)) he
  unfold angle at ha
  have heq := mul_right_cancel₀ (by positivity : 2*π ≠ 0)
    ((div_left_inj' hk'.ne').mp (mul_right_cancel₀ hs.ne' ha))
  exact hit (by exact_mod_cast heq)

private lemma construct (hk : 3 ≤ k) (S : Finset ℕ) (t : ℕ) (ht : t ∉ S) :
    ∃ u : ℕ → ℝ, (∀ n, 0 ≤ u n) ∧ 0 < u t ∧ (∀ n ∈ S, u n = 0) ∧
      ∃ y < 1/2, Localized k u y := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun n => if n = 0 then 1 else 2, fun _ => by simp only; split <;> norm_num,
      by simp only; split <;> norm_num, by simp, 1/4, by norm_num, ?_⟩
    simpa [Localized,kernel] using fejer_bound hk
  | @insert i S _ ih =>
    rw [mem_insert,not_or] at ht
    obtain ⟨u,hu,hu',hz,y,hy,hl⟩ := ih ht.2
    obtain ⟨s,hs,hs',h⟩ := separate hk hy ht.1
    let b := cos (angle k s i)
    refine ⟨diff k s b (diff k s b u),?_,?_,?_,y+s+s,hs',(hl.diff hs b).diff hs b⟩
    · intro n
      unfold diff
      rw [← mul_assoc,← sq]
      exact mul_nonneg (sq_nonneg _) (hu _)
    · unfold diff
      rw [← mul_assoc,← sq]
      exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h))) hu'
    · intro n hn
      rcases mem_insert.mp hn with rfl|hn
      · simp [diff,b]
      · simp [diff,hz n hn]

/-- A triangular cosine kernel with nonnegative coefficients, vanishing at
all orders in `S`, strictly positive at `t`, and bounded away from the endpoints. -/
theorem spectral_filter (hk : 3 ≤ k) (S : Finset ℕ) (t : ℕ) (ht : t ∉ S) :
    ∃ u : ℕ → ℝ, (∀ n, 0 ≤ u n) ∧ 0 < u t ∧ (∀ n ∈ S, u n = 0) ∧
      ∃ M > (0:ℝ), ∀ R : ℕ, ∀ x ∈ Set.Icc (1/2 : ℝ) (k-1/2),
        |comb k R (u 0) (fun j => u (j+1)) x| ≤ M := by
  obtain ⟨u,hu,hu',hz,y,hy,M,hM,h⟩ := construct hk S t ht
  refine ⟨u,hu,hu',hz,M,hM,?_⟩
  rintro R x ⟨hx,hx'⟩
  exact h R x ⟨by linarith, by linarith⟩

end Filters
end Erdos975
