import Submission.T.Fast
import Submission.T.Opt

noncomputable section
namespace Erdos104.T
open Erdos104 D A M W Filter Topology
variable {s : Stream} {g : Pay}

namespace ForecastAux

def clip (B x : ℝ) : ℝ := min (max x (-B)) B

lemma clip_bound {B : ℝ} (hB : 0 < B) (x : ℝ) : |clip B x| ≤ B := by
  exact abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

lemma clip_dist (B x y : ℝ) : |clip B x - clip B y| ≤ |x-y| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (abs_max_sub_max_le_abs _ _ _) ?_)
  simp

lemma clip_error {B z : ℝ} (hz : |z| ≤ B) (x : ℝ) : (z - clip B x)^2 ≤ (z - x)^2 := by
  have he : clip B z = z := by
    rw [clip, max_eq_left (abs_le.mp hz).1, min_eq_left (abs_le.mp hz).2]
  have hd := clip_dist B z x
  rw [he] at hd
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2

def variation (c : Clock) (x : Pair → ℝ) := c.avg fun p => |x (c.step p) - x p|

def loss (c : Clock) (z x : Pair → ℝ) := c.avg fun p => (z p - x p)^2

def trial (B t : ℝ) (x v : Pair → ℝ) (p : Pair) := clip B (x p + t * v p)

variable {c : Clock} {A B : ℝ}

lemma avg_bound (hc : (c.P.card : ℝ) ≤ A * c.m) {K : ℝ} (hk : 0 ≤ K)
    (x : Pair → ℝ) (hx : ∀ p ∈ c.P, x p ≤ K) : c.avg x ≤ A * K := by
  apply (div_le_iff₀ c.pos).mpr
  calc
    _ ≤ ∑ _p ∈ c.P, K := Finset.sum_le_sum hx
    _ = (c.P.card : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ A * c.m * K := mul_le_mul_of_nonneg_right hc hk
    _ = _ := by ring

lemma variation_trial (c : Clock) (B t : ℝ) (x v : Pair → ℝ) :
    variation c (trial B t x v) ≤ variation c x + |t| * variation c v := by
  unfold variation Clock.avg
  rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ c.pos.le
  refine Finset.sum_le_sum fun p _ => (clip_dist B _ _).trans ?_
  rw [show x (c.step p) + t * v (c.step p) - (x p + t * v p) =
      x (c.step p) - x p + t * (v (c.step p) - v p) by ring, ← abs_mul]
  exact abs_add_le _ _

lemma slow_trial {x v : Pay} (hx : Slow s x) (hv : Slow s v) (B t : ℝ) :
    Slow s (fun i => trial B t (x i) (v i)) := by
  have ht := hx.add (hv.const_mul |t|)
  rw [mul_zero, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_
    (fun i => variation_trial (s i) B t (x i) (v i))
  exact fun i => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (s i).pos.le

/-- A step along a bounded test improves the loss by twice its residual pairing,
up to a quadratic error. Clipping back to the allowed interval can only help. -/
lemma trial_gain (hc : (c.P.card : ℝ) ≤ A * c.m) (z x v : Pair → ℝ)
    (hz : ∀ p ∈ c.P, |z p| ≤ B) (hv : ∀ p ∈ c.P, |v p| ≤ 1) (t : ℝ) :
    2*t*c.avg (fun p => v p * (z p - x p)) + loss c z (trial B t x v) ≤
      loss c z x + A * t^2 := by
  have hk := avg_bound hc (sq_nonneg t) (fun _ => t^2) (fun _ _ => le_rfl)
  refine le_trans ?_ (add_le_add le_rfl hk)
  unfold loss Clock.avg
  rw [← mul_div_assoc, ← add_div, ← add_div, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ c.pos.le
  refine Finset.sum_le_sum fun p hp => ?_
  refine le_trans (add_le_add le_rfl (clip_error (hz p hp) (x p + t * v p))) ?_
  have hvp := pow_le_pow_left₀ (abs_nonneg _) (hv p hp) 2
  rw [sq_abs, one_pow] at hvp
  linarith only [mul_le_mul_of_nonneg_left hvp (sq_nonneg t)]

end ForecastAux
open ForecastAux

theorem forecast (h : Limited s) (hg : Bounded s g) :
    ∃ f : Pay, Bounded s f ∧ Slow s f ∧ Cheap s (g-f) ∧ Cheap s (-(g-f)) := by
  obtain ⟨A,hA,hc⟩ := h
  obtain ⟨B,hB,hz⟩ := hg
  let P (i : ℕ) (x : Pair → ℝ) := ∀ p ∈ (s i).P, |x p| ≤ B
  let cost (i : ℕ) := variation (s i)
  let score (i : ℕ) (x : Pair → ℝ) := -loss (s i) (g i) x
  have hn : ∀ᶠ i in s.U, ∀ x, P i x → 0 ≤ cost i x := by
    exact Eventually.of_forall fun i x _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (s i).pos.le
  have hb : ∃ r, ∀ᶠ i in s.U, ∀ x, P i x → score i x ≤ r := by
    refine ⟨0, Eventually.of_forall fun i x _ => neg_nonpos.mpr ?_⟩
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (s i).pos.le
  have h0 : ∃ x : Pay, ∃ r : ℝ, ∀ᶠ i in s.U,
      P i (x i) ∧ cost i (x i) = 0 ∧ r ≤ score i (x i) := by
    refine ⟨0,-(A * B^2),?_⟩
    filter_upwards [hc,hz] with i hi hgi
    refine ⟨fun p _ => by simpa using hB.le, by simp [cost, variation, Clock.avg],
      neg_le_neg (avg_bound hi (sq_nonneg B) _ ?_)⟩
    intro p hp
    simpa only [Pi.zero_apply, sub_zero, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (hgi p hp) 2
  obtain ⟨f,r,hf,hs,hr,hopt⟩ := attain s P cost score hn hb h0
  have slow : Slow s f := hs
  have test (v : Pay) (hv : ∀ᶠ i in s.U, ∀ p ∈ (s i).P, |v i p| ≤ 1) (hsv : Slow s v)
      (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in s.U, (s i).avg (fun p => v i p * (g i p - f i p)) ≤ ε := by
    let t := ε / A
    have ht : 0 < t := div_pos he hA
    have hat : A*t = ε := by unfold t; field_simp
    let y : Pay := fun i => trial B t (f i) (v i)
    have hy : ∀ᶠ i in s.U, P i (y i) := Eventually.of_forall fun _ _ _ => clip_bound hB _
    have hd : 0 < t*ε/2 := by positivity
    have hu := hopt y hy (slow_trial slow hsv B t) _ hd
    have hl : ∀ᶠ i in s.U, r - t*ε/2 < score i (f i) :=
      hr.eventually (lt_mem_nhds (sub_lt_self _ hd))
    filter_upwards [hc,hz,hv,hu,hl] with i hi hgi hvi hui hli
    have gain := trial_gain hi (g i) (f i) (v i) hgi hvi t
    unfold score y at hui
    unfold score at hli
    apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
    linarith only [gain,hui,hli,congrArg (fun a => a*t) hat]
  have hsub : Bounded s (g-f) := by
    refine ⟨B+B,add_pos hB hB,?_⟩
    filter_upwards [hz,hf] with i hgi hfi p hp
    exact (abs_sub _ _).trans (add_le_add (hgi p hp) (hfi p hp))
  have hneg : Bounded s (-(g-f)) := by simpa only [Bounded, Pi.neg_apply, abs_neg] using hsub
  have lim : Limited s := ⟨A,hA,hc⟩
  refine ⟨f,⟨B,hB,hf⟩,slow,cheap_of_test lim hsub ?_,cheap_of_test lim hneg ?_⟩
  · intro v hv hsv
    exact test v (hv.mono fun i hi p hp => by
      rw [abs_of_nonneg (hi p hp).1]; exact (hi p hp).2) hsv
  · intro v hv hsv
    have hv' : ∀ᶠ i in s.U, ∀ p ∈ (s i).P, |(-v) i p| ≤ 1 := by
      filter_upwards [hv] with i hi p hp
      rw [Pi.neg_apply, Pi.neg_apply, abs_neg, abs_of_nonneg (hi p hp).1]
      exact (hi p hp).2
    have hs' : Slow s (-v) := by
      simpa only [Slow, Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hsv
    simpa only [Pi.neg_apply, Pi.sub_apply, neg_mul, mul_neg] using test (-v) hv' hs'

end Erdos104.T
