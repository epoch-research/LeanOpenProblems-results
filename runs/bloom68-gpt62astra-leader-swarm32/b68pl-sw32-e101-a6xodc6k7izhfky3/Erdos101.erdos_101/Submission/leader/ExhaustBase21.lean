import Mathlib

/-! Raw finite-window quantitative data accepted by the uniform-degree
exhaustion procedure. -/
namespace Erdos101.Seed.Ordinal
open Filter
open scoped Classical
noncomputable section

structure ScaleInputs {E L : Type*} (A : E → Finset L) (O : ℝ → Finset E) (V : ℝ → Finset L)
    (a b C : ℝ) (m : ℕ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  C_pos : 0 < C
  size : ∀ᶠ R : ℝ in atTop, ((V R).card:ℝ) ≤ C*R
  escape : ∀ δ : ℝ, 0 < δ → ∀ᶠ R : ℝ in atTop, (((O R) \ ((O R).filter (fun e => A e ⊆ V R))).card:ℝ) ≤ δ*R^2
  cap : ∀ e, (A e).card ≤ m
  pair : ∀ ⦃e f l p⦄, p≠l → l∈A e → p∈A e → l∈A f → p∈A f → e=f
  support : ∀ l, ∀ᶠ R : ℝ in atTop, l∈V R ∧ ∃ S : Finset E, S ⊆ O R ∧ b*R ≤ (S.card:ℝ) ∧
    (∀ e∈S, l∈A e) ∧ ∀ e∈S, ∀ p∈A e, a*R ≤ (((O R).filter (fun u => p∈A u)).card:ℝ)

end
end Erdos101.Seed.Ordinal
