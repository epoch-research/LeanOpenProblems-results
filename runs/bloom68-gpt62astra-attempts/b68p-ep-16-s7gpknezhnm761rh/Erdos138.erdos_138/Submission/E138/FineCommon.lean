import Submission.E138.Common
namespace E138
noncomputable section
open scoped ContDiff
abbrev Vect (m : ℕ) := Fin m → ℝ
/-- A scalar observable unaffected by changing integer representatives. -/
def TorPeriodic {m : ℕ} (F : Vect m → ℝ) : Prop :=
  ∀ (x : Vect m) (z : Fin m → ℤ), F (fun j => x j + (z j : ℝ)) = F x
/-- Two smooth periodic observables, with a fixed scalar combination curving on each short chord. -/
structure FinePair (m : ℕ) where
  F : Vect m → ℝ
  G : Vect m → ℝ
  H : Vect m → ℝ
  smoothF : ContDiff ℝ ∞ F
  smoothG : ContDiff ℝ ∞ G
  perF : TorPeriodic F
  perG : TorPeriodic G
  bound : ℝ
  radius : ℝ
  bend : ℝ
  bound_nonneg : 0 ≤ bound
  bounded : ∀ x, |H x| ≤ bound
  radius_pos : 0 < radius
  bend_pos : 0 < bend
  curved : ∀ (x v : Vect m) (u : ℝ), |u| * ‖v‖ ≤ radius →
    bend * ‖v‖^2 ≤ deriv (deriv (fun t : ℝ => G (x + t • v) - H x * F (x + t • v))) u
/-- A fixed coarse patch for the fine points and two small scalar bins. -/
abbrev FineKey (m : ℕ) := (Fin m → ℤ) × ℤ × ℤ × ℤ
/-- Coordinates of a key: fixed patch, return checksum, first bin, second bin. -/
def packKey {m : ℕ} (patch : Fin m → ℤ) (T f g : ℤ) : FineKey m := (patch, T, f, g)
/-- Predict the exact patch and checksum, and bin counters to within one. -/
def Nearby {m : ℕ} (x p : FineKey m) : Prop :=
  x.1 = p.1 ∧ x.2.1 = p.2.1 ∧ |x.2.2.1 - p.2.2.1| ≤ 1 ∧ |x.2.2.2 - p.2.2.2| ≤ 1
end
end E138
