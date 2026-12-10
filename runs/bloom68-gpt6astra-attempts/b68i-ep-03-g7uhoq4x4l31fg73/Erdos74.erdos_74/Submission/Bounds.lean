import Submission.FiniteCertificate

/-!
# Quantitative thresholds for local bipartization
-/

namespace Erdos74Counterexample

/-- A radius large enough to splice across an annulus avoiding all remaining exceptional edges. -/
def radius : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 * (n + 1) + 2) * (2 * radius n + 10)

@[simp] theorem radius_zero : radius 0 = 0 := rfl
@[simp] theorem radius_succ (n : ℕ) :
    radius (n + 1) = (2 * (n + 1) + 2) * (2 * radius n + 10) := rfl

theorem radius_step (n : ℕ) : radius n < radius (n + 1) := by
  rw [radius_succ]
  nlinarith

theorem radius_strictMono : StrictMono radius := strictMono_nat_of_lt_succ radius_step

theorem radius_mono : Monotone radius := radius_strictMono.monotone

theorem radius_annulus_room {i t : ℕ} (h : i < t) :
    (2 * i) * (2 * radius i + 4) + 3 < radius t := by
  have hi : (2 * i) * (2 * radius i + 4) + 3 < radius (i + 1) := by
    rw [radius_succ]
    nlinarith
  exact hi.trans_le (radius_mono h)

/-- A finite certificate bound, enlarged by `t` to ensure it is unbounded. -/
def threshold (t : ℕ) : ℕ :=
  t + finiteCertificateBound t (1000 * (t + 1) * (radius t + 1))

theorem le_threshold (t : ℕ) : t ≤ threshold t := Nat.le_add_right _ _

theorem certificateBound_le_threshold (t : ℕ) :
    finiteCertificateBound t (1000 * (t + 1) * (radius t + 1)) ≤ threshold t :=
  Nat.le_add_left _ _

end Erdos74Counterexample
