import Submission.Proof.Schedule2
/-! Progression-cancellation inputs to the arbitrary prime-set transfer. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Shelf2
open Restrict30 Filter Finset Real
open scoped ArithmeticFunction.Moebius Classical
/-- An absolute log-power saving for the unrestricted Möbius function in primitive
progressions throughout one dyad. It suffices to pay `q` later in the exponent. -/
def Full : Prop := ∀ C A : ℕ, ∀ᶠ x : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (log x)^C →
  ∀ (r : (ZMod q)ˣ) (y : ℕ), x ≤ y → y ≤ 2*x+1 →
    |∑ n ∈ ap x y r, ((μ n:ℤ):ℝ)| ≤ (x:ℝ)/(log x)^A
/-- A rich shelf in one of `S,Sᶜ`, valid on all moderately long cells at ambient scale `x`. -/
def Thin (S : Set ℕ) (x q : ℕ) (k : ℝ) : Prop :=
  ∀ (a b : ℕ) (u : (ZMod q)ˣ), (x:ℝ)^(0.85:ℝ) ≤ (b:ℝ)-a →
    (((ap a b u).filter (All S)).card:ℝ) ≤ k*((b:ℝ)-a)/((q:ℝ)*(log x)^(0.44:ℝ))
def Shelves : Prop := ∀ C : ℕ, ∃ k : ℝ, 0 < k ∧ ∀ᶠ x : ℕ in atTop,
  ∀ (q:ℕ), 0 < q → (q:ℝ) ≤ (log x)^C → ∀ S : Set ℕ, Thin S x q k ∨ Thin Sᶜ x q k
end Erdos970.Shelf2
