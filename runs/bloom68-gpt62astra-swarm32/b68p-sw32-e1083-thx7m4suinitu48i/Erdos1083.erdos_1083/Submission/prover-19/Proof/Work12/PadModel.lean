import Submission.Proof.Work.PolarCanonical5

/-! # Packet for reversing a compressed polarity into a split quadratic space

Only the blue embedding and its pullback form are fixed. Proper label maps on red may
choose one irreducible component at a time, provided the whole linear color is recovered.
-/
namespace Erdos1083.Pad12
open PolarClaims5 QuadraticMap Module

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A completion, with witnesses chosen on all actual red spaces, uniformly for blue tests. -/
structure Model (P B e : ℕ) (Q : QuadraticForm ℝ V) (X : Finset (Space (Dual V))) where
  W : Type
  [add : AddCommGroup W]
  [module : Module ℝ W]
  [fd : FiniteDimensional ℝ W]
  Q' : QuadraticForm ℝ W
  dim : finrank ℝ W = 2*B+2
  pos : sigPos Q' = B+1
  neg : sigNeg Q' = B+1
  j : V →ₗ[ℝ] W
  inj : Function.Injective j
  form : ∀ v w, associated Q' (j v) (j w) = associated Q v w
  pi : W →ₗ[ℝ] Dual V
  pair : ∀ z v, associated Q' z (j v) = pi z v
  lift : Space (Dual V) → Space W
  recover : ∀ U ∈ X, (lift U).map pi = U
  canon : ∀ U ∈ X, RealCanon (associated Q') (B-P+e) (lift U)

attribute [instance] Model.add Model.module Model.fd

end Erdos1083.Pad12
