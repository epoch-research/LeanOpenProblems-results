import Submission.Finite
/-! Weighted sieve by the second moment on disjoint groups of primes. -/
noncomputable section
namespace Moat.Sieve
open Finset
open scoped BigOperators

/-- Test an approximation to a weighted count against all additional congruence
conditions at coprime moduli. `a` is the main density, `B` bounds boundary errors. -/
def Pseudo (N : ℕ) (I : Finset SP) (X : ℕ → ℝ) (a B : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], (∀ i ∈ I, Nat.Coprime q i.p) →
  ∀ f : ZMod q → ℝ, (∀ x, |f x| ≤ 1) →
    |(∑ m ∈ range N, X m * f m) - (N:ℝ)*a*(𝔼 x, f x)| ≤ (q:ℝ)*B

abbrev Lists := (i : SP) → Finset (F i)

def rate (A : Lists) (i : SP) : ℝ := ((A i).card:ℝ) / i.p

variable {N : ℕ} {I J : Finset SP} {X : ℕ → ℝ} {a B : ℝ}

theorem Pseudo.mono (h : Pseudo N J X a B) (hs : J ⊆ I) {B' : ℝ} (hB : B ≤ B') :
    Pseudo N I X a B' := by
  intro q _ hq f hf
  exact (h q (fun i hi ↦ hq i (hs hi)) f hf).trans (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))

end Moat.Sieve
