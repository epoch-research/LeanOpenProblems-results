import FormalConjecturesUtil

/-! # Real isometric actions of abstract additive groups -/

namespace Radial1

structure Rep (V : Type*) [AddMonoid V] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  op : V → H →ₗᵢ[ℝ] H
  zero_op : ∀ x, op 0 x = x
  add_op : ∀ a b x, op (a + b) x = op a (op b x)

end Radial1

namespace Radial1

/-- A function on the real line is bounded and vanishes outside a bounded set. -/
def Small (f : ℝ → ℝ) : Prop :=
  ∃ R M : ℝ, 0 ≤ R ∧ 0 ≤ M ∧ (∀ x, |f x| ≤ M) ∧ (∀ x, R < |x| → f x = 0)

/-- A translation-invariant extension of integration, on arbitrary small functions. -/
structure Mean where
  app : (ℝ → ℝ) → ℝ
  add : ∀ {f g : ℝ → ℝ}, Small f → Small g → app (f + g) = app f + app g
  smul : ∀ (a : ℝ) {f : ℝ → ℝ}, Small f → app (a • f) = a * app f
  pos : ∀ {f : ℝ → ℝ}, Small f → (∀ x, 0 ≤ f x) → 0 ≤ app f
  trans : ∀ {f : ℝ → ℝ}, Small f → ∀ s : ℝ, app (fun x => f (x+s)) = app f
  regular : ∀ {f : ℝ → ℝ}, Small f → MeasureTheory.Integrable f →
    app f = ∫ x, f x

/-- Vanishing of an averaged linear phase with a continuous compactly supported weight. -/
def LinearCancellation.{u} (L : Mean) : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ρ : Rep ℝ H) (v w : H),
    (∀ y : H, Continuous (fun t : ℝ => ρ.op t y) → inner ℝ v y = 0) →
    ∀ a b : ℝ, a ≠ 0 → ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
    L.app (fun t => φ t * inner ℝ (ρ.op (a*t+b) v) w) = 0

end Radial1
