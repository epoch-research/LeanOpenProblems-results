import Submission.Proof.Work.NonmixedClaim22

/-! # From the nonpositive alternative of the dual cutter to full chart routing

The cutter does not assert that any one chamber misses the entire null cone.
Instead it gives `∀ x, (∀ i, 0 ≤ walls i x * walls i q) → Q x ≤ 0` on the
**whole ambient**. This is enough even on the wall itself. Sort by the set of
nonnegative indices, then by the face-plane key, then by the signed matrix key.
-/
noncomputable section
namespace Erdos1083.NonmixedClaim22
open PolarClaims5 BareWitness ZoneChart Matrix Module Submodule
open QuadraticMap (associated)
open scoped Matrix
variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]
  {A B : ℕ} {Q : QuadraticForm ℝ V}
  (I : V ≃ₗ[ℝ] E × F) (hQ : ∀ z, Q z = ‖(I z).1‖^2 - ‖(I z).2‖^2)
  (hE : finrank ℝ E = A) (hF : finrank ℝ F = B+1) (hAB : A ≤ B) (walls : ι → Dual V)


def NonposAt (Q : QuadraticForm ℝ V) (walls : ι → Dual V) (q : V) : Prop :=
  ∀ x, (∀ j, 0 ≤ walls j x * walls j q) → Q x ≤ 0

open Classical in

def positiveSet (q : V) := Finset.univ.filter fun j => 0 ≤ walls j q









include hQ hE hF hAB


















































omit [Fintype ι] hQ hE hF hAB in


theorem nonpos_pullback {W : Type*} [AddCommGroup W] [Module ℝ W] (j : V →ₗ[ℝ] W) (f : W → ℝ)
    (hf : ∀ v, f (j v) = Q v) (wall : ι → W →ₗ[ℝ] ℝ) (q : V)
    (good : ∀ x : W, (∀ i, 0 ≤ wall i x * wall i (j q)) → f x ≤ 0) :
    NonposAt Q (fun i => (wall i).comp j) q := fun v h => hf v ▸ good (j v) h

end Erdos1083.NonmixedClaim22
