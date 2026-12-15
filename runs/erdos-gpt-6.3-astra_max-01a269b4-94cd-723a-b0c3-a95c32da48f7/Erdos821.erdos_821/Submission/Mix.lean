import Submission.Plane
/-! Two subsidiary terms of the dispersion method. -/
noncomputable section
namespace E821.Frame
open Finset Real
variable (a : Frame)

def diag (N R c : ℕ) (α V : ℕ → ℝ) :=
  ∑ r ∈ dy R, (r:ℝ) * ∑ m ∈ belt c r, ∑ n ∈ a.pool N,
    if r ∣ n*m-1 then (α n * V ((n*m-1)/r))^2 else 0

def mult (R q : ℕ) := (dy R).filter (q ∣ ·)

def grid (R c n q : ℕ) (V : ℕ → ℝ) :=
  ∑ r ∈ mult R q, ∑ y ∈ Ico (c*n) (4*c*n) with n ∣ r*y+1, V y

def cell (R c n q b : ℕ) := grid R c n q (fun y => if b ∣ y then 1 else 0)

def GridOK (N R c : ℕ) : Prop :=
  ∀ n ∈ a.pool N, ∀ q : ℕ, 0 < q → q ≤ a.K^1000 →
    |grid R c n q a.single - 3*(c:ℝ)*a.mean1*(mult R q).card| ≤
      (c:ℝ)*R*tau n^2/a.K^30000
end E821.Frame
