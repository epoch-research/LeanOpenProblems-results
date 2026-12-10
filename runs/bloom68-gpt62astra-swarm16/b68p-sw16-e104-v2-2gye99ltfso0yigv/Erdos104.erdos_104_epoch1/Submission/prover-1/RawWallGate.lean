import Mathlib
namespace Erdos104.RawRedraw
open Finset
noncomputable section
open Classical in
attribute [local instance] propDecidable
def wallStar (a b c q : ℂ) : Prop := (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧ dist q a = 1 ∧ dist q b = 1 ∧ dist q c = 1
def WallGate (p0 : ℕ) : Prop := ∀ j J : ℕ, ∃ r0 : ℕ, ∀ r ≥ r0, ∀ {E : Type} (es : Finset E)
  (a b c q : E → ℂ) (n : ℕ), r^p0 ≤ n → (es.image a).card ≤ n → (es.image b).card ≤ n →
  (es.image c).card ≤ n → Set.InjOn q es → (∀ e ∈ es, wallStar (a e) (b e) (c e) (q e)) →
  ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ J*r → (∀ e ∈ es, MvPolynomial.eval ![(b e).re,(b e).im] F = 0) →
  ¬ n^2 ≤ j*es.card

end
end Erdos104.RawRedraw
