import Submission.ShortSwitch
import Submission.TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-! ShortPlace. -/

namespace Erdos101.ShortSwitch
open Finset TauCeti AlgebraicGeometry
open scoped BigOperators Classical WithZero
variable {k F V : Type*} [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F)

noncomputable def mass (D : Divisor k F) : ℤ := Divisor.degree |D|
lemma mass_nn (D : Divisor k F) : 0 ≤ mass D := Divisor.degree_nonneg (abs_nonneg _)
lemma mass_neg (D : Divisor k F) : mass (-D) = mass D := by rw [mass, abs_neg]; rfl
lemma mass_add (D E : Divisor k F) : mass (D+E) ≤ mass D + mass E := by
  simpa only [mass,Divisor.degree_add] using Divisor.degree_le_of_le (abs_add_le D E)

noncomputable def divCost (m : V → Divisor k F) (u : V) (g : Fˣ) (v : V) : ℤ :=
  mass (m u - m v - Divisor.principal hF g)

noncomputable def placeError (m : V → Divisor k F) : Error V Fˣ where
  eval u g v := (divCost hF m u g v).toNat
  one u := by simp [divCost,mass]
  inverse u v g := by
    dsimp only [divCost]; rw [Divisor.principal_inv]
    rw [show m v - m u - -Divisor.principal hF g = -(m u - m v - Divisor.principal hF g) by abel,mass_neg]
  tri u v w g h := by
    dsimp only [divCost]; rw [Divisor.principal_mul]
    rw [show m u-m w-(Divisor.principal hF g + Divisor.principal hF h) =
        (m u-m v-Divisor.principal hF g)+(m v-m w-Divisor.principal hF h) by abel]
    have := mass_add (m u - m v - Divisor.principal hF g) (m v-m w-Divisor.principal hF h)
    omega

lemma loopCost (m : V → Divisor k F) (r : V) (g : Fˣ) :
    divCost hF m r g r = 2 * Divisor.degree (Divisor.poles hF g) := by
  rw [divCost,sub_self,zero_sub,mass_neg,mass]
  have h := congrArg (Divisor.degree (F:=F) (k:=k)) (abs_sub_eq_two_nsmul_negPart (Divisor.principal hF g))
  simpa only [Divisor.poles,Divisor.degree_sub,Divisor.degree_principal,sub_zero,map_nsmul,nsmul_eq_mul, Nat.cast_ofNat] using h

theorem small_gains [Fintype V] (G : SimpleGraph V) (d L s : ℕ) (hd : 0<d)
    (hn : Fintype.card V ≤ L*d) (hg : ∀ u, d ≤ (neighbors G u).card) (m : V → Divisor k F)
    (step : ∀ u v, G.Adj u v → ∃ g : Fˣ, divCost hF m u g v ≤ s) :
    ∃ sc : V → Fˣ, ∀ u v, G.Reachable u v → ∀ g : Fˣ, divCost hF m u g v ≤ s →
      2*Divisor.degree (Divisor.poles hF (sc u*g/sc v)) ≤ (6*L+1:ℕ)*s := by
  obtain ⟨sc,hw⟩ := switch G d L s hd hn hg (placeError hF m) (fun u v h ↦ by
    obtain ⟨g,hg⟩ := step u v h; exact ⟨g,(Int.toNat_le.mpr hg)⟩)
  refine ⟨sc,fun u v h g hb ↦ ?_⟩
  have he := hw u v h g (Int.toNat_le.mpr hb); dsimp only [placeError] at he
  have h' := Int.toNat_le.mp he
  rw [loopCost] at h'
  simpa only [div_eq_mul_inv,Nat.cast_mul] using h'

end Erdos101.ShortSwitch
