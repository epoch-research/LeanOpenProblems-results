import Submission.Proof.Profile4.Common

/-! # Rapid convergence of the two delay profiles

The half-sum averages its old values, while the weighted half-difference satisfies
an integral equation on a moving window of length one. On successive unit intervals
both equations give contraction factors tending to zero.
-/

set_option autoImplicit false
noncomputable section
namespace Profile4
open Set Filter MeasureTheory
open scoped Topology

namespace Decay

/-- The mean of the profiles. -/
def h (R : Raw) (x : ℝ) := (R.g true x + R.g false x) / 2
/-- The half-difference of the profiles. -/
def k (R : Raw) (x : ℝ) := (R.g true x - R.g false x) / 2
/-- The mass of the half-difference. -/
def d (R : Raw) (x : ℝ) := x * k R x

variable (R : Raw)

lemma continuous_h : Continuous (h R) := ((R.cont true).add (R.cont false)).div_const _
lemma continuous_k : Continuous (k R) := ((R.cont true).sub (R.cont false)).div_const _
lemma continuous_d : Continuous (d R) := continuous_id.mul (continuous_k R)

private lemma lower_zero {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) : R.g false x = 0 := by
  have he : x * R.g false x = 0 := R.left false x hx.1 hx.2
  exact (mul_eq_zero.mp he).resolve_left (by linarith [hx.1])

private lemma lower_int_zero {z : ℝ} (hz : z ∈ Icc (1 : ℝ) 2) :
    (∫ t in (1 : ℝ)..z, R.g false t) = 0 := by
  calc
    _ = ∫ _ in (1 : ℝ)..z, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hz.1] at ht
      exact lower_zero R ⟨ht.1, ht.2.trans hz.2⟩
    _ = 0 := by simp

/-- Both mass equations may be integrated from the same initial point. -/
private lemma upper_mass {x : ℝ} (hx : 2 ≤ x) :
    x * R.g true x = 2 + ∫ t in (1 : ℝ)..(x - 1), R.g false t := by
  by_cases hx' : 3 ≤ x
  · have he := R.eq_int true x hx'
    norm_num at he
    have ha := intervalIntegral.integral_add_adjacent_intervals
      ((R.cont false).intervalIntegrable 1 2 (μ := volume))
      ((R.cont false).intervalIntegrable 2 (x - 1) (μ := volume))
    rw [lower_int_zero R (z := 2) (by constructor <;> norm_num), zero_add] at ha
    rwa [← ha]
  · rw [lower_int_zero R ⟨by linarith, by linarith⟩, add_zero]
    exact R.left true x (by linarith) (le_of_not_ge hx')

private lemma lower_mass {x : ℝ} (hx : 2 ≤ x) :
    x * R.g false x = ∫ t in (1 : ℝ)..(x - 1), R.g true t := by
  have he := R.eq_int false x hx
  norm_num at he
  exact he

lemma mean_eq {x : ℝ} (hx : 2 ≤ x) :
    x * h R x = 1 + ∫ t in (1 : ℝ)..(x - 1), h R t := by
  simp only [h, intervalIntegral.integral_div, intervalIntegral.integral_add
    ((R.cont true).intervalIntegrable ..) ((R.cont false).intervalIntegrable ..)]
  linarith only [upper_mass R hx, lower_mass R hx]

lemma difference_eq {x : ℝ} (hx : 2 ≤ x) :
    d R x = 1 - ∫ t in (1 : ℝ)..(x - 1), k R t := by
  simp only [d, k, intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((R.cont true).intervalIntegrable ..) ((R.cont false).intervalIntegrable ..)]
  linarith only [upper_mass R hx, lower_mass R hx]

private lemma initial {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    x * h R x = 1 ∧ d R x = 1 := by
  have hF : x * R.g true x = 2 := R.left true x hx.1 (by change x ≤ 3; linarith [hx.2])
  have hf : x * R.g false x = 0 := R.left false x hx.1 hx.2
  unfold h d k
  constructor <;> linarith only [hF, hf]

private lemma deriv_d {x : ℝ} (hx : 2 < x) : HasDerivAt (d R) (-k R (x - 1)) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ ∫ t in (1 : ℝ)..y, k R t) (k R (x - 1)) (x - 1) :=
    intervalIntegral.integral_hasDerivAt_right ((continuous_k R).intervalIntegrable ..)
      (continuous_k R).aestronglyMeasurable.stronglyMeasurableAtFilter (continuous_k R).continuousAt
  have hs := (hasDerivAt_id x).sub_const 1
  have hi : HasDerivAt (fun y : ℝ ↦ 1 - ∫ t in (1 : ℝ)..(y - 1), k R t) (-k R (x - 1)) x := by
    simpa [Function.comp_def] using (hp.comp x hs).const_sub 1
  apply hi.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy using difference_eq R hy.le

/-- The characteristic cancellation in the difference equation: its moving average
is exactly `(x - 1) * d x`, with no additive constant. -/
lemma difference_window {x : ℝ} (hx : 2 ≤ x) :
    (x - 1) * d R x = ∫ t in (x - 1)..x, d R t := by
  have hshift : Continuous (fun t : ℝ ↦ d R (t - 1)) :=
    (continuous_d R).comp (continuous_id.sub continuous_const)
  have he : (∫ t in (2 : ℝ)..x, d R t - d R (t - 1)) =
      (x - 1) * d R x - (2 - 1) * d R 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
      (((continuous_id.sub continuous_const).mul (continuous_d R)).continuousOn)
    · intro y hy
      have hd := ((hasDerivAt_id y).sub_const (1 : ℝ)).mul (deriv_d R hy.1)
      change HasDerivAt (fun t : ℝ ↦ (t - 1) * d R t) (d R y - d R (y - 1)) y
      rw [show d R y - d R (y - 1) = 1 * d R y + (y - 1) * (-k R (y - 1)) by
        simp [d, sub_eq_add_neg]]
      exact hd
    · exact ((continuous_d R).sub hshift).intervalIntegrable ..
  have h12 : (∫ t in (1 : ℝ)..2, d R t) = 1 := by
    calc
      _ = ∫ _ in (1 : ℝ)..2, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
        exact (initial R ht).2
      _ = 1 := by norm_num
  rw [intervalIntegral.integral_sub ((continuous_d R).intervalIntegrable ..) (hshift.intervalIntegrable ..),
    intervalIntegral.integral_comp_sub_right, initial R (x := 2) (by constructor <;> norm_num) |>.2] at he
  norm_num at he
  have ha := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_d R).intervalIntegrable 1 2 (μ := volume)) ((continuous_d R).intervalIntegrable 2 x)
  have hb := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_d R).intervalIntegrable 1 (x - 1) (μ := volume)) ((continuous_d R).intervalIntegrable (x - 1) x)
  linarith only [he, ha, hb, h12]

private abbrev block (a : ℝ) := Icc a (a + 1)

/-- Induction on unit intervals, with an arbitrary real starting point. -/
private lemma propagate {P : ℝ → Prop} {a : ℝ}
    (h₀ : ∀ x ∈ block a, P x)
    (hs : ∀ b, a ≤ b → (∀ x ∈ block b, P x) → ∀ x ∈ block (b + 1), P x) :
    ∀ x, a ≤ x → P x := by
  have H (n : ℕ) : ∀ x ∈ Icc a (a + (n : ℝ) + 1), P x := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      intro x hx
      have hn := Nat.cast_nonneg (α := ℝ) n
      by_cases hx' : x ≤ a + (n : ℝ) + 1
      · exact ih x ⟨hx.1, hx'⟩
      · apply hs (a + n) (by linarith) (fun t ht ↦ ih t ⟨by linarith [ht.1], ht.2⟩) x
        constructor
        · exact le_of_not_ge hx'
        · have htop := hx.2
          rw [Nat.cast_succ] at htop
          linarith
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (x - a)
  exact H n x ⟨hx, by linarith⟩

private lemma abs_int_le {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, |f t| ≤ B) : |∫ t in a..b, f t| ≤ (b - a) * B := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := f) (C := B)
    (by intro t ht; rw [uIoc_of_le hab] at ht; exact_mod_cast hf t ⟨ht.1.le, ht.2⟩)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm B] using hi

/-- A quantitative version of the averaging principle for the mean, centered at
an arbitrary number `z`. -/
private lemma mean_estimate {a x z B : ℝ} (ha : 1 ≤ a) (hx : x ∈ block (a + 1))
    (hprev : ∀ t ∈ block a, |h R t - z| ≤ B) :
    x * |h R x - z| ≤ (a + 1) * |h R (a + 1) - z| + (x - (a + 1)) * B := by
  have hbase := mean_eq R (x := a + 1) (by linarith)
  rw [add_sub_cancel_right] at hbase
  have hnext := mean_eq R (x := x) (by linarith [hx.1])
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_h R).intervalIntegrable 1 a (μ := volume)) ((continuous_h R).intervalIntegrable a (x - 1))
  have he : x * (h R x - z) = (a + 1) * (h R (a + 1) - z) + ∫ t in a..(x - 1), (h R t - z) := by
    rw [intervalIntegral.integral_sub ((continuous_h R).intervalIntegrable ..) (continuous_const.intervalIntegrable ..),
      intervalIntegral.integral_const, smul_eq_mul]
    linarith only [hbase, hnext, hadj]
  have hi := abs_int_le (f := fun t ↦ h R t - z) (a := a) (b := x - 1) (B := B)
    (by linarith [hx.1]) (fun t ht ↦ hprev t ⟨ht.1, by linarith [ht.2, hx.2]⟩)
  calc
    x * |h R x - z| = |x * (h R x - z)| := by rw [abs_mul, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x)]
    _ = _ := congrArg abs he
    _ ≤ |(a + 1) * (h R (a + 1) - z)| + |∫ t in a..(x - 1), (h R t - z)| := abs_add_le ..
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + 1)]; linarith only [hi]

private lemma mean_ball_tail {a z B : ℝ} (ha : 1 ≤ a)
    (H : ∀ x ∈ block a, |h R x - z| ≤ B) : ∀ x, a ≤ x → |h R x - z| ≤ B := by
  apply propagate H
  intro b hb hprev x hx
  have he := mean_estimate R (ha.trans hb) hx hprev
  have hend := hprev (b + 1) ⟨by linarith, le_rfl⟩
  apply le_of_mul_le_mul_left (a := x) _ (by linarith [hx.1])
  linarith only [he, mul_le_mul_of_nonneg_left hend (by linarith : 0 ≤ b + 1)]

/-- The supremum of the eventual lower bounds of `h`. The trapping property
will put it in every closed ball containing a single unit block of `h`. -/
def center : ℝ := sSup {l : ℝ | ∃ t : ℝ, ∀ y, t ≤ y → l ≤ h R y}

private lemma center_in_ball {a z B : ℝ} (ha : 1 ≤ a) (H : ∀ x ∈ block a, |h R x - z| ≤ B) :
    |center R - z| ≤ B := by
  let S := {l : ℝ | ∃ t : ℝ, ∀ y, t ≤ y → l ≤ h R y}
  have htail := mean_ball_tail R ha H
  have hlo : z - B ∈ S := ⟨a, fun y hy ↦ by linarith [(abs_le.mp (htail y hy)).1]⟩
  have hhi : ∀ l ∈ S, l ≤ z + B := by
    rintro l ⟨t, ht⟩
    have h₁ := ht (max a t) (le_max_right ..)
    have h₂ := (abs_le.mp (htail (max a t) (le_max_left ..))).2
    linarith
  change |sSup S - z| ≤ B
  have h₁ := le_csSup (s := S) ⟨z + B, hhi⟩ hlo
  have h₂ := csSup_le (s := S) ⟨z - B, hlo⟩ hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma center_ge_half : 1 / 2 ≤ center R := by
  have hi : ∀ x ∈ block 1, |h R x - 3 / 4| ≤ 1 / 4 := by
    intro x hx
    have hx₁ := hx.1
    have hx₂ : x ≤ 2 := by linarith [hx.2]
    have he := (initial R ⟨hx₁, hx₂⟩).1
    have hp : 0 < x := by linarith
    have hl : 1 / 2 ≤ h R x := le_of_mul_le_mul_left (a := x) (by linarith) hp
    have hu : h R x ≤ 1 := le_of_mul_le_mul_left (a := x) (by linarith) hp
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [(abs_le.mp (center_in_ball R le_rfl hi)).1]

/-- Once the old block lies within `B` of the center, every value on the new
block is within `2B/a` of the common left endpoint value. So is the center. -/
private lemma mean_contract {a B : ℝ} (ha : 3 ≤ a) (hB : 0 ≤ B)
    (H : ∀ t ∈ block a, |h R t - center R| ≤ B) {x : ℝ} (hx : x ∈ block (a + 1)) :
    a * |h R x - center R| ≤ 4 * B := by
  let v := h R (a + 1)
  have hend : |h R (a + 1) - center R| ≤ B := H _ ⟨by linarith, le_rfl⟩
  have hold : ∀ t ∈ block a, |h R t - v| ≤ 2 * B := by
    intro t ht
    have ht' := abs_sub_le (h R t) (center R) (h R (a + 1))
    rw [abs_sub_comm (center R)] at ht'
    dsimp [v]
    linarith [H t ht]
  have hnew : ∀ y ∈ block (a + 1), |h R y - v| ≤ 2 * B / a := by
    intro y hy
    have he := mean_estimate R (by linarith : 1 ≤ a) hy hold
    simp only [v, sub_self, abs_zero, mul_zero, zero_add] at he
    apply (le_div_iff₀ (by linarith : 0 < a)).2
    calc
      |h R y - v| * a ≤ y * |h R y - v| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith [hy.1]) (abs_nonneg _)
      _ ≤ (y - (a + 1)) * (2 * B) := he
      _ ≤ 1 * (2 * B) := mul_le_mul_of_nonneg_right (by linarith [hy.2]) (by positivity)
      _ = _ := one_mul _
  have hc := center_in_ball R (by linarith : 1 ≤ a + 1) hnew
  have hdist := abs_sub_le (h R x) v (center R)
  rw [abs_sub_comm v (center R)] at hdist
  have hfin : |h R x - center R| ≤ (2 * B / a) + (2 * B / a) := by linarith [hnew x hx]
  calc
    a * |h R x - center R| ≤ a * ((2 * B / a) + (2 * B / a)) := mul_le_mul_of_nonneg_left hfin (by linarith)
    _ = 4 * B := by field_simp [show a ≠ 0 by linarith]; ring

/-- Evaluate the moving-window identity at a maximum on the new block. Its RHS
is bounded by the larger of the old bound and this maximum; the new-block
maximum cannot dominate unless it is zero. -/
private lemma difference_contract {a B : ℝ} (ha : 3 ≤ a) (hB : 0 ≤ B)
    (H : ∀ t ∈ block a, |d R t| ≤ B) {x : ℝ} (hx : x ∈ block (a + 1)) :
    a * |d R x| ≤ B := by
  obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMaxOn (s := block (a + 1))
    (nonempty_Icc.mpr (by linarith)) (continuous_d R).abs.continuousOn
  have hdom : ∀ t ∈ Icc (y - 1) y, |d R t| ≤ max B |d R y| := by
    intro t ht
    by_cases hle : t ≤ a + 1
    · exact (H t ⟨by linarith [ht.1, hy.1], hle⟩).trans (le_max_left ..)
    · exact ((isMaxOn_iff.mp hm) t ⟨le_of_not_ge hle, ht.2.trans hy.2⟩).trans (le_max_right ..)
  have him : a * |d R y| ≤ max B |d R y| := calc
    _ ≤ (y - 1) * |d R y| := mul_le_mul_of_nonneg_right (by linarith [hy.1]) (abs_nonneg _)
    _ = |(y - 1) * d R y| := by rw [abs_mul, abs_of_nonneg (by linarith [hy.1] : 0 ≤ y - 1)]
    _ = |∫ t in (y - 1)..y, d R t| := congrArg abs (difference_window R (by linarith [hy.1]))
    _ ≤ (y - (y - 1)) * max B |d R y| := abs_int_le (by linarith) hdom
    _ = _ := by ring
  have hsmall : a * |d R y| ≤ B := by
    by_cases hle : |d R y| ≤ B
    · rwa [max_eq_left hle] at him
    · rw [max_eq_right (le_of_not_ge hle)] at him
      nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg (d R y))]
  exact (mul_le_mul_of_nonneg_left ((isMaxOn_iff.mp hm) x hx) (by linarith : 0 ≤ a)).trans hsmall

private def errorSize (x : ℝ) := max |h R x - center R| |d R x|

private lemma continuous_errorSize : Continuous (errorSize R) :=
  ((continuous_h R).sub continuous_const).abs.max (continuous_d R).abs

private lemma errorSize_nonneg (x : ℝ) : 0 ≤ errorSize R x :=
  (abs_nonneg _).trans (le_max_left ..)

private lemma errorSize_contract {a B : ℝ} (ha : 3 ≤ a) (hB : 0 ≤ B)
    (H : ∀ t ∈ block a, errorSize R t ≤ B) {x : ℝ} (hx : x ∈ block (a + 1)) :
    a * errorSize R x ≤ 4 * B := by
  have hm := mean_contract R ha hB (fun t ht ↦ (le_max_left ..).trans (H t ht)) hx
  have hd := difference_contract R ha hB (fun t ht ↦ (le_max_right ..).trans (H t ht)) hx
  unfold errorSize
  rcases le_total |h R x - center R| |d R x| with hc | hc
  · rw [max_eq_right hc]; linarith
  · rwa [max_eq_left hc]

/-- A contraction by `4/a` on successive blocks eventually improves on *any*
exponential barrier: take `a ≥ 4 exp(2q)`, since a new point and a point on
the preceding block are at distance at most two. -/
private lemma errorSize_decay (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → errorSize R x ≤ C * Real.exp (-A * x) := by
  let q := |A|
  let s := max 3 (4 * Real.exp (2 * q))
  have hq : 0 ≤ q := abs_nonneg _
  have hs : 3 ≤ s := le_max_left ..
  have hw : Continuous (fun x : ℝ ↦ errorSize R x * Real.exp (q * x)) :=
    (continuous_errorSize R).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn (s := Icc 1 (s + 1))
    (nonempty_Icc.mpr (by linarith)) hw.continuousOn
  let C := errorSize R u * Real.exp (q * u)
  have hC : 0 ≤ C := mul_nonneg (errorSize_nonneg R _) (Real.exp_pos _).le
  have hinit (x : ℝ) (hx : x ∈ Icc 1 (s + 1)) : errorSize R x ≤ C * Real.exp (-q * x) := calc
    _ = (errorSize R x * Real.exp (q * x)) * Real.exp (-q * x) := by
      rw [mul_assoc, ← Real.exp_add, show q * x + -q * x = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (isMaxOn_iff.mp hu x hx) (Real.exp_pos _).le
  have htail : ∀ x, s ≤ x → errorSize R x ≤ C * Real.exp (-q * x) := by
    apply propagate (a := s) (fun x hx ↦ hinit x ⟨by linarith [hx.1], hx.2⟩)
    intro a ha hprev x hx
    let B := C * Real.exp (-q * a)
    have hB : 0 ≤ B := mul_nonneg hC (Real.exp_pos _).le
    have hprev' : ∀ t ∈ block a, errorSize R t ≤ B := by
      intro t ht
      exact (hprev t ht).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.1 (neg_nonpos.mpr hq))) hC)
    have hstep := errorSize_contract R (hs.trans ha) hB hprev' hx
    have hcoef : 4 * Real.exp (q * (x - a)) ≤ a := calc
      _ ≤ 4 * Real.exp (2 * q) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) hq
      _ ≤ s := le_max_right ..
      _ ≤ a := ha
    have he : Real.exp (-q * a) = Real.exp (q * (x - a)) * Real.exp (-q * x) := by
      rw [← Real.exp_add]; congr 1; ring
    apply le_of_mul_le_mul_left (a := a) _ (by linarith)
    calc
      a * errorSize R x ≤ 4 * B := hstep
      _ = (4 * Real.exp (q * (x - a))) * (C * Real.exp (-q * x)) := by dsimp [B]; rw [he]; ring
      _ ≤ a * (C * Real.exp (-q * x)) := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hC (Real.exp_pos _).le)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hstrong : errorSize R x ≤ C * Real.exp (-q * x) := by
    rcases le_total s x with h | h
    · exact htail x h
    · exact hinit x ⟨hx, by linarith⟩
  exact hstrong.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self A)) (by linarith : 0 ≤ x))) hC)

private lemma profile_error_le (b : Bool) {x : ℝ} (hx : 1 ≤ x) :
    |R.g b x - center R| ≤ 2 * errorSize R x := by
  have hk : |k R x| ≤ |d R x| := by
    rw [d, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x)]
    simpa using mul_le_mul_of_nonneg_right hx (abs_nonneg (k R x))
  have he : |R.g b x - h R x| = |k R x| := by
    cases b with
    | false => rw [show R.g false x - h R x = -k R x by unfold h k; ring, abs_neg]
    | true => rw [show R.g true x - h R x = k R x by unfold h k; ring]
  calc
    _ ≤ |R.g b x - h R x| + |h R x - center R| := abs_sub_le ..
    _ ≤ errorSize R x + errorSize R x := add_le_add (he.le.trans (hk.trans (le_max_right ..))) (le_max_left ..)
    _ = _ := by ring

/-- Rapid convergence, with constants uniform in the choice of profile. -/
theorem profile_decay (A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b (x : ℝ), 1 ≤ x →
    |R.g b x - center R| ≤ C * Real.exp (-A * x) := by
  obtain ⟨C, hC, h⟩ := errorSize_decay R A
  refine ⟨2 * C, by positivity, fun b x hx ↦ ?_⟩
  calc
    _ ≤ 2 * errorSize R x := profile_error_le R b hx
    _ ≤ 2 * (C * Real.exp (-A * x)) := mul_le_mul_of_nonneg_left (h x hx) (by norm_num)
    _ = _ := by ring

end Decay

/-- The common positive limit of the two raw profiles, with all exponential error bounds. -/
noncomputable def limitData (R : Raw) : LimitData R where
  c := Decay.center R
  cpos := by linarith [Decay.center_ge_half R]
  decay := Decay.profile_decay R

theorem exists_limitData (R : Raw) : Nonempty (LimitData R) := ⟨limitData R⟩

end Profile4
