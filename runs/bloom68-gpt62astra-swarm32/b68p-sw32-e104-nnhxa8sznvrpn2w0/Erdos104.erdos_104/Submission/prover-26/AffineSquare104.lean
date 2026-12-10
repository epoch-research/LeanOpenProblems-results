import Submission.ChordFiber104
import Submission.MixedTaylor104

/-!
# A mixed square class forces reciprocal affine coordinate maps

Use the simple branch at squared separation `4` to discharge the transverse
chord test. Only the column is required to be plane-generic.
-/

namespace Erdos104.AffineSquare

open scoped TensorProduct
open ChordMap (ev)

universe u

variable {k F G K : Type u} [Field k] [CharZero k] [Field F] [Field G] [Field K]
  [Algebra k F] [Algebra k G] [Algebra (F ⊗[k] G) K] [IsFractionRing (F ⊗[k] G) K]
variable [IsAlgClosed k] [FinTrdeg k F]
variable {x x' : F × F} {y y' : G × G} {f g : RatFunc k}
variable (hx₁ : Transcendental k x.1) (hx₂ : Transcendental k x.2)
  (hy : AlgebraicIndependent k ![y.1, y.2])
  (hf : ∀ a : k, f ≠ RatFunc.C a) (hg : ∀ a : k, g ≠ RatFunc.C a)
  (hx'₁ : x'.1 = ev f x.1) (hx'₂ : x'.2 = ev g x.2)
  (hy'₁ : y'.1 = ev f y.1) (hy'₂ : y'.2 = ev g y.2)
  (h : IsSquare (algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x y) /
    algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x' y')))

include hx₁ hx₂ hy hf hg hx'₁ hx'₂ hy'₁ hy'₂ h

omit [IsAlgClosed k] [FinTrdeg k F] in
/-- Exact constants of a supplied derivation suffice; no algebraic closedness
or finiteness of transcendence degree is needed in this form. -/
theorem affine_of_square_of_derivation (δ : Derivation k F F)
    (hδ : ∀ a : F, δ a = 0 → a ∈ Set.range (algebraMap k F)) :
    ∃ (m : kˣ) (b d : k), f = RatFunc.C (m : k) * RatFunc.X + RatFunc.C b ∧
      g = RatFunc.C ((m : k)⁻¹) * RatFunc.X + RatFunc.C d := by
  have hd : δ x.1 ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := hδ _ hz
    exact hx₁ (ha ▸ isAlgebraic_algebraMap a)
  refine ChordFiber.affine_of_transverse_test (dy := δ x.2) hx₁ hx₂ hy hd
    (c := 4) (by norm_num) f g hf hg ?_
  intro W _ _ θ ψ hsep hvel
  have hv₀ : (θ x.1 - ψ y.1) * (θ x.2 - ψ y.2) = 4 := by
    rw [map_ofNat] at hsep
    linear_combination hsep
  have hv₁ : θ (δ x.1) * (θ x.2 - ψ y.2) + θ (δ x.2) * (θ x.1 - ψ y.1) ≠ 0 := by
    intro hz
    apply hvel
    linear_combination -hz
  have hb := MixedTaylor.mixed_branch_of_simple θ ψ x x' y y' h δ hδ (Or.inr hv₀) hv₁
  have he : (ψ (ev f y.1) - θ (ev f x.1)) * (ψ (ev g y.2) - θ (ev g x.2)) =
      (θ x'.1 - ψ y'.1) * (θ x'.2 - ψ y'.2) := by
    rw [hx'₁, hx'₂, hy'₁, hy'₂]
    ring
  dsimp only
  rw [he, map_ofNat]
  rcases hb with h₀ | h₄
  · rw [h₀, zero_mul]
  · rw [h₄, sub_self, mul_zero]

/-- Over algebraically closed constants in characteristic zero and for a row
field of finite transcendence degree, the mixed square forces reciprocal
affine maps. No derivation or transverse specialization is an input. -/
theorem affine_of_square :
    ∃ (m : kˣ) (b d : k), f = RatFunc.C (m : k) * RatFunc.X + RatFunc.C b ∧
      g = RatFunc.C ((m : k)⁻¹) * RatFunc.X + RatFunc.C d := by
  obtain ⟨δ, hδ⟩ := EulerDeriv.exists_derivation_constants_eq k F
  exact affine_of_square_of_derivation hx₁ hx₂ hy hf hg hx'₁ hx'₂ hy'₁ hy'₂ h δ
    (fun a ha => (hδ a).mp ha)

end Erdos104.AffineSquare
