import Submission.Corr
import Submission.Trim
import Submission.Merge
/-! Sieve parameters. All estimates use a common upper bound K for powers of log X. -/
noncomputable section
namespace E821
open Finset Real
open scoped Classical

def rough (Y n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ≤ Y → ¬ p ∣ n

def harm (S : Finset ℕ) := ∑ j ∈ S, (j:ℝ)⁻¹

/-- Hierarchy: K (large log power), Q (subpower), J, label primes ≤ Y,
Y^t (cost of expanding the markers), U (a small fixed power of X). -/
structure Frame where
  X : ℕ
  K : ℕ
  U : ℕ
  Y : ℕ
  t : ℕ
  Q : ℕ
  J : ℕ
  S : Finset ℕ
  b : Band
  l : ℕ
  kbig : 1000000 ≤ K
  kq : K^200000 ≤ Q
  kt : K^200000 ≤ 2^t
  qj : Q < J
  jy : 2*J ≤ Y
  yu : (Y^t)^1000 ≤ U
  ux : U^1000 ≤ X
  logSize : X^8 ≤ 2^K
  moments : Moments (K:ℝ) (X^8) 500
  block : S ⊆ dy J
  prime : ∀ j ∈ S, j.Prime
  supply : 1/(K:ℝ) ≤ harm S
  labels : ∀ p ∈ b.P, 2*J < p ∧ p ≤ Y
  labelmass : 1/(K:ℝ) ≤ b.main
  marker : (l.factorial:ℝ)*2^l / b.L^l ≤ K
  mean : |b.ave l t - b.main| ≤ 1/(K:ℝ)^100000
  corr : b.Corr l X U K Q S

namespace Frame
variable (a : Frame)

def pool (N : ℕ) := (dy N).filter (rough a.Y)

def large (d : ℕ) := rough (a.K^4000) d ∧ a.b.clean d

/-- One family of large divisor tests, with real weights. -/
def val (D : Finset ℕ) (f : ℕ → ℝ) (u : ℕ) := a.b.mark a.l u *
  ∑ d ∈ D, ∑ j ∈ a.S, if d*j ∣ u then f d else 0

def density (D : Finset ℕ) (f : ℕ → ℝ) (q : ℕ) := a.b.main *
  (∑ d ∈ D, if q ∣ d then f d / (d:ℝ) else 0) * harm a.S

def weight (D : Finset ℕ) := a.val D (fun _ => 1)
def mass (D : Finset ℕ) := a.b.main * harm D * harm a.S

def Small (N : ℕ) (f : ℕ → ℝ) := ∀ n ∈ a.pool N, |f n| ≤ a.K * tau n

/-- A dyadic Type II box, with the approximating divisor of size R=N/H. -/
structure Span (N M R H c : ℕ) : Prop where
  nr : N = R*H
  mr : M = 2*R*c
  rp : 1 ≤ R
  cp : 1 ≤ c
  nh : N ≤ M
  lo : a.X ≤ 128*N*M
  hi : N*M ≤ a.X
  u : a.U ≤ 2*N
  hlo : a.K^2000 ≤ H
  hhi : H ≤ a.K^12000

/-- Admissible remaining factors. -/
structure Tail (N c : ℕ) (D : Finset ℕ) (f : ℕ → ℝ) : Prop where
  good : ∀ d ∈ D, a.large d
  size : ∀ d ∈ D, 2*N*d*a.U ≤ c*N^2
  bound : ∀ d ∈ D, |f d| ≤ (a.K:ℝ)^2

/-- Length 3*c*r, aligned with complete residue systems. -/
def belt (c r : ℕ) := Ioc (c*r) (4*c*r)

def ray (N : ℕ) (α V : ℕ → ℝ) (r m : ℕ) :=
  ∑ n ∈ a.pool N, if r ∣ n*m-1 then α n * V ((n*m-1)/r) else 0

def scale (N M : ℕ) := (N:ℝ)^2 * M

def energy (R c : ℕ) (v : ℕ → ℕ → ℝ) :=
  ∑ r ∈ dy R, (r:ℝ) * ∑ m ∈ belt c r, (v r m)^2

def inner (R c : ℕ) (v w : ℕ → ℕ → ℝ) :=
  ∑ r ∈ dy R, (r:ℝ) * ∑ m ∈ belt c r, v r m * w r m

/-- Comparison energy, including the diagonal, without a coprimality restriction. -/
def ref (N R c : ℕ) (α : ℕ → ℝ) :=
  3*(c:ℝ) * ∑ r ∈ dy R, (r:ℝ) * ∑ n ∈ a.pool N, ∑ n' ∈ a.pool N,
    if n ≡ n' [MOD r] then α n * α n' else 0

end Frame
end E821
