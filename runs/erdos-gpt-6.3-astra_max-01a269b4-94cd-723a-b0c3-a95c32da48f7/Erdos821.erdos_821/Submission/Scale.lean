import Submission.Mellin
/-! Parameters for the dyadic mean square argument. -/
noncomputable section
namespace E821
open Finset Real

structure BoxOK (P : ℝ) (J R H q s U : ℕ) : Prop where
  hp : 1000 ≤ P
  hj : 1 ≤ J
  hr : 1 ≤ R
  hh : 2 ≤ H
  hq : 1 ≤ q
  hq' : (q:ℝ) ≤ P
  hlog : 4*log ((8*R*J*H:ℕ):ℝ) ≤ P
  hs : 1 ≤ s
  hsp : (s:ℝ) ≤ P
  hpw : R*H ≤ J^s
  hsl : 4*log (((2*J)^s:ℕ):ℝ) ≤ P
  hu : P^(400*s) ≤ (U:ℝ)
  hu' : U^5 ≤ H
  hv : ∀ b : ℕ, ∀ m ∈ modes (R*H), (U:ℤ) < |m| →
    ‖dir P (slab H q b) (fun _ => 1) m‖ ≤ (H:ℝ) * P^2 / U

/-- Centered test at x, with f supported on the (possibly shifted) interval. -/
def window (I : Finset ℕ) (D : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  (D:ℂ)⁻¹ * ∑ x ∈ I, if n ∈ Ioc x (x+D) then f x else 0

def bigBox (R J H : ℕ) := Icc (R*J*H) (8*R*J*H)
end E821
