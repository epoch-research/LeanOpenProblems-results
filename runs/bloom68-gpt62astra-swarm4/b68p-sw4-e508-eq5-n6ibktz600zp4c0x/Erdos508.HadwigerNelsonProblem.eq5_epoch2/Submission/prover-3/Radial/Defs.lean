import Submission.Radial.Core

noncomputable section
namespace Radial

/-- A scalar function which is uniformly bounded. -/
def Bd {α : Type*} (f : α → ℝ) : Prop := ∃ C : ℝ, ∀ x, |f x| ≤ C

/-- A translation-invariant mean (laws asserted only on bounded functions). -/
structure IM (G : Type*) [AddCommGroup G] where
  avg : (G → ℝ) → ℝ
  add : ∀ f g, Bd f → Bd g → avg (fun x => f x + g x) = avg f + avg g
  smul : ∀ (c : ℝ) f, Bd f → avg (fun x => c * f x) = c * avg f
  mono : ∀ f g, Bd f → Bd g → (∀ x, f x ≤ g x) → avg f ≤ avg g
  const : ∀ c : ℝ, avg (fun _ => c) = c
  shift : ∀ f, Bd f → ∀ h : G, avg (fun x => f (x + h)) = avg f

/-- Abstract action by real orthogonal operators (not necessarily continuous in the group). -/
structure Rep (G E : Type*) [AddCommGroup G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  U : G → E ≃ₗᵢ[ℝ] E
  zero : ∀ v, U 0 v = v
  add : ∀ x y v, U (x+y) v = U x (U y v)

/-- Test functions forming the squared radius profiles. -/
def Admissible (p : Polynomial ℝ*) : Prop :=
  (∀ x : I, Tiny (p.eval (x : ℝ*))) ∧
  (∀ k : ℕ, ∃ C : ℝ, |p.coeff k| ≤ (C : ℝ*))

end Radial
