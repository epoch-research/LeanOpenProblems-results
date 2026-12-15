import Submission.Horizon
import Submission.Rank
import Submission.Project
import Submission.Ram
/-! Kernels in the dispersion estimate. -/
noncomputable section
namespace E821.Frame
open Finset Real
open scoped Classical
variable (a : Frame)

def capped (D : Finset ℕ) (f : ℕ → ℝ) (q : ℕ) : ℂ := a.density D f q

def base (D : Finset ℕ) (f : ℕ → ℝ) (h : ℕ) : ℝ :=
  (pole a.Q h (a.capped D f) (a.capped D f)).re

def rowTerm (V : ℕ → ℝ) (n u : ℕ) := if n ∣ u then V (u/n) else 0

def raw (α V : ℕ → ℝ) (h n k u : ℕ) := α n * α k * (rowTerm V n u * rowTerm V k (u+h))

def model (α : ℕ → ℝ) (p : ℂ) (n k : ℕ) := (α n:ℂ)*α k * (p / ((n:ℂ)*k))

def diff (α V : ℕ → ℝ) (p : ℂ) (h x y n k : ℕ) : ℂ :=
  ∑ u ∈ Ico x y, ((raw α V h n k u:ℂ) - model α p n k)

def tie (R h n k : ℕ) : ℝ :=
  if n ≡ k [MOD h] ∧ k+h*R ≤ n ∧ n < k+h*(2*R) then ((n-k)/h : ℕ) else 0

def discrepancy (R h : ℕ) (α V : ℕ → ℝ) (p : ℝ) (n k u : ℕ) :=
  tie R h n k * (raw α V h n k u - α n * α k * (p / ((n:ℝ)*k)))

def off (N R H c : ℕ) (α V : ℕ → ℝ) :=
  ∑ h ∈ Icc 1 H, ∑ n ∈ a.pool N, ∑ k ∈ a.pool N, tie R h n k *
    ∑ u ∈ Ico (c*n*k) (4*c*n*k), raw α V h n k u

def offRef (N R H c : ℕ) (α : ℕ → ℝ) :=
  ∑ h ∈ Icc 1 H, ∑ n ∈ a.pool N, ∑ k ∈ a.pool N,
    tie R h n k * (α n * α k * (3*c:ℝ))

def spec (N R c : ℕ) (α : ℕ → ℝ) :=
  3*(c:ℝ) * ∑ r ∈ dy R, power r (a.K^1000) (a.pool N) α

def proj (N : ℕ) (α : ℕ → ℝ) := project (a.K^1000) (a.pool N) α

def single (u : ℕ) := a.weight {1} u
def mean1 := a.mass {1}

/-- A rectangular discrepancy bound, for all intervals in a parameter and in u. -/
def Strips {ι : Type} (I : Finset ι) (z t : ℕ) (p : ι → ℕ) (F : ι → ℕ → ℝ)
    (e : ℝ) : Prop := ∀ A B x y : ℕ, z ≤ x → x ≤ y → y ≤ t →
      |∑ i ∈ I with p i ∈ Ico A B, ∑ u ∈ Ico x y, F i u| ≤ e
end E821.Frame
