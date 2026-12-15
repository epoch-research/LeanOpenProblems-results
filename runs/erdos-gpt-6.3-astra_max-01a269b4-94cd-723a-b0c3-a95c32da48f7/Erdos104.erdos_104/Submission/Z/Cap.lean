import Submission.Z.Plane

noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology

private lemma tent_nonexpanding (a r u v : ℝ) :
    |tent a r u - tent a r v| ≤ |u - v| := by
  unfold tent
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (u - a) (v - a)

private lemma tent_clip_eq (a : ℝ) {r : ℝ} (hr : 0 < r) (y : ℝ) :
    tent a r (clip (a-r) (a+r) y) = tent a r y := by
  have hz {t : ℝ} (h : t ≤ a-r ∨ a+r ≤ t) : tent a r t = 0 := by
    apply max_eq_left
    rcases h with h | h
    · linarith [neg_le_abs (t - a)]
    · linarith [le_abs_self (t - a)]
  unfold clip
  rcases le_total (a+r) y with h | h
  · rw [min_eq_left h, max_eq_right (show a-r ≤ a+r by linarith), hz (.inr le_rfl), hz (.inr h)]
  rw [min_eq_right h]
  rcases le_total (a-r) y with h' | h'
  · rw [max_eq_right h']
  · rw [max_eq_left h', hz (.inl le_rfl), hz (.inl h')]

lemma row_estimate {P : Finset Pair} {x : Pair → ℝ} (b : Rows P x)
    (l : V) (g f : Pair → ℝ) (X : ℝ → ℝ) (hx : Monotone X) (a : ℝ)
    {r L : ℝ} (hr : 0 < r) (hl : 0 < L) (hb : ∀ p ∈ P, |f p| ≤ L) :
    ∑ p ∈ row P l, tent a r (X (x p)) * (g p + f p - f (b.step p)) ≤
      ∑ p ∈ row P l, tent a r (X (x p)) * g p + 4*r*L := by
  let c : Rows P (X ∘ x) :=
    { b with inc := fun p hp q hq e h => hx (b.inc p hp q hq e h) }
  let w (p : Pair) := tent a r (X (x p))
  let u (p : Pair) := clip (a-r) (a+r) (X (x p))
  have hvar : ∑ p ∈ row P l, |u p - u (b.step p)| ≤ 4*r :=
    (c.clip_var l (show a-r ≤ a+r by linarith)).trans_eq (by ring)
  have hw (p q : Pair) : |w q - w p| ≤ |u p - u q| := by
    rw [abs_sub_comm]
    simpa only [u, w, tent_clip_eq a hr] using tent_nonexpanding a r (u p) (u q)
  -- Shift the product around the row so that the difference falls on the tent.
  change ∑ p ∈ row P l, w p * (g p + f p - f (b.step p)) ≤
    ∑ p ∈ row P l, w p * g p + 4*r*L
  calc
    _ = (∑ p ∈ row P l, w p * g p) +
        ∑ p ∈ row P l, (w (b.step p) - w p) * f (b.step p) := by
      simp only [mul_sub, mul_add, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [add_sub_assoc, b.sum_row l (fun p => w p * f p)]
    _ ≤ _ := by
      refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_right hvar hl.le))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hw p (b.step p)) (hb _ (b.bij.1 (mem_row.mp hp).1))
        (abs_nonneg _) (abs_nonneg _)

end Erdos104.Z
