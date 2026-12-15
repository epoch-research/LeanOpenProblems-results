import Submission.Scale
import Submission.Tau
import Submission.Cutoff
/-! Divisor weights and their local averages. -/
noncomputable section
namespace E821
open Finset

def dv (D : Finset ℕ) (A : ℕ → ℂ) (n : ℕ) := ∑ d ∈ D, if d ∣ n then A d else 0

def den (D : Finset ℕ) (A : ℕ → ℂ) (q : ℕ) :=
  ∑ d ∈ D, if q ∣ d then A d / (d:ℂ) else 0

def jdv (D : Finset ℕ) (A : ℕ → ℂ) (S : Finset ℕ) (n : ℕ) :=
  ∑ d ∈ D, ∑ j ∈ S, if d*j ∣ n then A d else 0

def jden (D : Finset ℕ) (A : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) :=
  ∑ d ∈ D, ∑ j ∈ S, if q ∣ d*j then A d / ((d*j:ℕ):ℂ) else 0

def sample (K : ℕ) (z : ℕ × ℕ) (F : ℕ → ℂ) (x : ℕ) :=
  (K:ℂ)⁻¹ * ∑ w ∈ Icc 1 K, e (((x+w:ℕ):ℝ) * ratf z) * F (x+w)

def dyads (L : ℕ) := (range L).image fun i => (2:ℕ)^i

def slabs (L V R J : ℕ) := (dyads L).filter fun H => V ≤ 8*R*J*H ∧ R*J*H ≤ 16*V

def onbox (D : Finset ℕ) (A : ℕ → ℂ) (S : Finset ℕ) (z : ℕ × ℕ)
    (v : ℕ → ℂ) (H : ℕ) := ∑ d ∈ D, ∑ j ∈ S, A d *
   ((∑ c ∈ dy H, e (((d*j*c:ℕ):ℝ) * ratf z) * v (d*j*c)) -
    if z.1 ∣ d*j then ((↑(d*j:ℕ):ℂ)⁻¹ * ∑ n ∈ dy (d*j*H), v n) else 0)

end E821
