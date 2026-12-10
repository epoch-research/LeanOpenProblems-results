import Submission.LowerFeature
/-! # Polynomial function graphs. -/
namespace Erdos571.Lower
noncomputable def polyFunc {K E B Z W : Type*} [CommSemiring K] [Fintype E] [Fintype B] [Fintype Z]
    (c : W × Mon E (B ⊕ Z) → K) (x : B → K) (z : Z → K) (w : W) : K :=
  evalPoly (fun u => c (w,u)) (Sum.elim x z)
@[simp] theorem map_polyFunc {K L E B Z W : Type*} [CommSemiring K] [CommSemiring L]
    [Fintype E] [Fintype B] [Fintype Z] (f : K →+* L) (c : W × Mon E (B ⊕ Z) → K)
    (x : B → K) (z : Z → K) (w : W) :
    f (polyFunc c x z w) = polyFunc (f ∘ c) (f ∘ x) (f ∘ z) w := by
  unfold polyFunc
  rw [map_evalPoly]
  congr 1
  funext i
  cases i <;> rfl
end Erdos571.Lower
