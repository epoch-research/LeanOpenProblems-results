import Submission.PhaseSeedBounds
import Submission.PhaseSeedIncidence

/-! The native positive-aperture seed for the two-bank construction. Rich
points use their own Cartesian coordinates, weak points the coordinates of
their negatives, so both bearings are taken on the small arctangent branch. -/

noncomputable section
namespace Erdos97.Counter
namespace SeedData

def foldedX : Label → ℝ
  | .inl i => richX (aperture i)
  | .inr e => weakX (aperture (lo e)) (aperture (hi e))

def foldedY : Label → ℝ
  | .inl i => richY (aperture i)
  | .inr e => weakY (aperture (lo e)) (aperture (hi e))

def labelRadius (l : Label) : ℝ := radius (foldedX l) (foldedY l)
def labelAngle (l : Label) : ℝ := bearing (foldedX l) (foldedY l)

lemma label_estimate (l : Label) : CartesianEstimate (foldedX l) (foldedY l)
    (u * (S l : ℝ)) (baseRad l + u ^ 2 * (corr l * (Q l : ℝ))) := by
  cases l with
  | inl i =>
    obtain ⟨hv₀, hv⟩ := aperture_bounds i
    convert rich_estimate hv₀ hv using 1 <;>
      simp [foldedX, foldedY, S, Q, baseRad, corr, aperture]
    ring
  | inr e =>
    obtain ⟨hv₀, hv⟩ := aperture_bounds (lo e)
    obtain ⟨hw₀, hw⟩ := aperture_bounds (hi e)
    convert weak_estimate hv₀ hv hw₀ hw using 1 <;>
      simp [foldedX, foldedY, S, Q, baseRad, corr, aperture] <;> ring

lemma angle_estimate (l : Label) : |labelAngle l / u - (S l : ℝ)| < err := by
  rw [div_sub' u_positive.ne', abs_div, abs_of_pos u_positive, div_lt_iff₀ u_positive,
    mul_comm err]
  calc
    _ ≤ 26 * M ^ 3 := (label_estimate l).angle
    _ ≤ 60 * M ^ 3 := by linarith only [pow_nonneg M_pos.le 3]
    _ < _ := cubic_slack

lemma radius_estimate (l : Label) :
    |(labelRadius l - baseRad l) / u ^ 2 - corr l * (Q l : ℝ)| < err := by
  have hp := pow_pos u_positive 2
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp, sub_sub, mul_comm err]
  exact (label_estimate l).norm.trans_lt quartic_slack

lemma label_bar (i : I) (e : Edge) (hInc : Incident i e) :
    labelRadius (.inr e) ^ 2 + labelRadius (.inl i) ^ 2 +
    2 * labelRadius (.inr e) * labelRadius (.inl i) *
    Real.cos (labelAngle (.inr e) - labelAngle (.inl i)) = 1 := by
  have hp : ∀ l, 0 < foldedX l := fun l =>
    lt_trans (by norm_num : (0 : ℝ) < 6 / 25) (label_estimate l).x_gt
  apply polar_bar (hp (.inl i)) (hp (.inr e))
  obtain ⟨hv₀, hv⟩ := aperture_bounds (lo e)
  obtain ⟨hw₀, hw⟩ := aperture_bounds (hi e)
  apply cartesian_bar (bend_for_pair hv₀ hv hw₀ hw)
  exact Or.imp (congrArg aperture) (congrArg aperture) hInc

lemma label_apart (i : I) (e : Edge) (hInc : Incident i e) :
    labelAngle (.inr e) ≠ labelAngle (.inl i) := by
  have hz (j : I) : 1 ≤ z j := Nat.one_le_pow j.val 1024 (by decide)
  have hgap : S (.inl i) + 1 ≤ S (.inr e) := by
    rcases hInc with rfl | rfl <;> simp only [S]
    · have := hz (hi e); omega
    · have := hz (lo e); omega
  have hgap' : (S (.inl i) : ℝ) + 1 ≤ (S (.inr e) : ℝ) := by exact_mod_cast hgap
  intro heq
  have he := (abs_lt.mp (angle_estimate (.inr e))).1
  have hi := (abs_lt.mp (angle_estimate (.inl i))).2
  rw [heq] at he
  linarith only [he, hi, hgap', show 2 * err < 1 by norm_num [err]]

end SeedData

open SeedData

/-- Eight rich points on the positive bank and one weak point per pair on the
negative bank, at the exact aperture `u = 1/2^320`. -/
noncomputable def native : Seed where
  rad := labelRadius
  ang := labelAngle
  rad_gt l := (label_estimate l).x_gt.trans_le (x_le_radius _ _)
  bar := label_bar
  apart := label_apart
  ang_est := angle_estimate
  rad_est := radius_estimate

end Erdos97.Counter
