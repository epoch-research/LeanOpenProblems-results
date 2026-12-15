import Submission.Lots
import Submission.Uniform
/-! Interfaces for the final choice of sieve parameters. -/
noncomputable section
namespace E821
open Finset Real Filter

/-- All parameters in the short divisor average have room at these scales. -/
structure Depth (k r X Y B U G : ℕ) : Prop where
  yu : (Y^(k^8))^1000 ≤ U
  ux : U^1000 ≤ X
  bg : B^20 < 2^(k^11)
  gap : 2*2^(k^13) < 2^(k^19)
  gy : 2^(k^19) ≤ Y
  xg : X ≤ G^(40000*r)
  len : 8*Y^(k^8)*2^(k^13)*G ≤ U

structure LabelsOK (b : Band) (l k K Y : ℕ) : Prop where
  primes : b.P = labelSet k
  min : ∀ p ∈ b.P, 2^(k^19) ≤ p
  max : ∀ p ∈ b.P, p < Y
  cost : exp (10*b.L) ≤ K
  size : b.L ≤ k
  mass : 1/(K:ℝ) ≤ b.main
  marker : (l.factorial:ℝ)*2^l / b.L^l ≤ K
  mean : |b.ave l (k^8) - b.main| ≤ 1/(K:ℝ)^100000

structure ShortSet (k K J : ℕ) (S : Finset ℕ) : Prop where
  min : 2^(k^11) ≤ J
  max : J ≤ 2^(k^13)
  block : S ⊆ dy J
  prime : ∀ j ∈ S, j.Prime
  supply : 1/(K:ℝ) ≤ harm S

/-- Output of the frame construction. `K` is a fixed power of `k = 2^l`. -/
structure Season (a : Frame) (l C r : ℕ) : Prop where
  K : a.K = 2^(l*C)
  X : a.X = 2^((2^l)^200)
  U : a.U = 2^((2^l)^200/(10000*r))
  P : a.b.P = labelSet (2^l)
end E821
