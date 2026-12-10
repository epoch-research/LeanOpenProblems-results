import Submission.DepthKernel11
import Submission.NearestPlace

/-! PlaceSampler11. -/

namespace Erdos101.LevelSample
open Finset Function BigOperators TauCeti AlgebraicGeometry
open scoped Classical WithZero
noncomputable section
variable {k F I A : Type*} [Field k] [Field F] [Algebra k F] [Fintype I] [Nonempty I] [Fintype A]

theorem uniform_places (hF : IsFunctionField k F) (L U : ℕ) (P : Finset (Place k F))
    (c : Place k F → I → I → ℕ) (x y : I → F) (DX : I → Divisor k F)
    (b u v : A → I) (H : ℕ) (hn : gate L U ≤ Fintype.card I)
    (hc : Recenter (fun p : P => c p.1)) (hdiag : ∀ p ∈ P, ∀ i, c p i i = 0)
    (sep₁ : ∀ a, b a ≠ u a) (sep₂ : ∀ a, b a ≠ v a)
    (re₁ : ∀ i j, #(univ.filter (fun a => b a = i ∧ u a = j)) ≤ U)
    (re₂ : ∀ i j, #(univ.filter (fun a => b a = i ∧ v a = j)) ≤ U)
    (rare : ∀ p ∈ P, ∀ l i, 0 < l → gate L U * (Levels.mixed b u v (cl c p l i)).card ≤ (Fintype.card I)^2)
    (curve : ∀ g : MvPolynomial (Fin 2) F, g ≠ 0 → g.totalDegree ≤ 2*deg L U →
      gate L U * #(univ.filter (fun i => MvPolynomial.eval ![x i,y i] g = 0)) ≤ Fintype.card I)
    (pair : ∀ i j, ∑ p ∈ P, p.degree*c p i j ≤ 2*H)
    (hX : ∀ i s, (![x i,y i,1] : Fin 3 → F) s ∈ riemannRochSpace (DX i))
    (hp : ∀ (p : Place k F) i, ∃ s, p.valuation ((![x i,y i,1] : Fin 3 → F) s) = WithZero.exp ((DX i).coeff p))
    (hm : ∀ p ∈ P, ∀ i j, 0 < c p i j → ∀ s t, let X := fun i ↦ (![x i,y i,1] : Fin 3 → F)
      p.valuation (X i s*X j t - X i t*X j s) ≤ WithZero.exp ((DX i).coeff p+(DX j).coeff p-(c p i j : ℤ)))
    (hH : ∀ i, Divisor.degree (DX i) ≤ H) :
    L * (∑ a, ∑ p ∈ P, p.degree * (c p (b a) (u a)).dist (c p (b a) (v a))) ≤ H*(Fintype.card I)^2 := by
  have sm (f : Place k F → ℕ) : ∑ p : P, f p = ∑ p ∈ P, f p := (sum_subtype _ (fun _ => Iff.rfl) f).symm
  have ub := uniform L U (fun p : P => c p.1) hc (fun p : P => p.1.degree) x y b u v H hn
    (fun p => hdiag p.1 p.2) sep₁ sep₂ re₁ re₂ (fun p => rare p.1 p.2) curve
    (fun i j => (sm (fun p => p.degree*c p i j)).le.trans (pair i j)) (by
      intro a ha
      have h := NearestDet.rectangular hF P (deg L U) (rectangle L U) (x ∘ a) (y ∘ a) ha (DX ∘ a)
        (fun i => hX (a i)) (fun p i j => c p (a i) (a j)) (fun p i => hp p (a i))
        (fun p hP i j _ e => hm p hP (a i) (a j) e) H (fun i => hH (a i))
      change (∑ v : P, v.1.degree * ∑ j, NearestDet.prior (fun i s => c v.1 (a i) (a s)) j) ≤ _
      rw [sm (fun v => v.degree * ∑ j, NearestDet.prior (fun i s => c v (a i) (a s)) j)]; simpa using h)
  rw [variation_cast] at ub
  have e (a : A) := sm (fun p => p.degree*(c p (b a) (u a)).dist (c p (b a) (v a)))
  simp_rw [e] at ub; exact_mod_cast ub

end
end Erdos101.LevelSample
